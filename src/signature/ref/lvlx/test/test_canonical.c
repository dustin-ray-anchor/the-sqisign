// Regression test for the canonical basis-change-matrix encoding (SUF-CMA,
// ePrint 2026/1305): honest signatures verify, the negated matrix (the other
// previously-valid encoding) is rejected, and many honest signatures still pass.

#include <stdio.h>
#include <string.h>
#include <stdint.h>

#include <verification.h>
#include <signature.h>

#include <mp.h>
#include <hd.h>
#include <encoded_sizes.h>

#include <tools.h>
#include <rng.h>
#include <bench_test_arguments.h>

// Negate all four matrix entries modulo 2^N, in place. This produces the other
// (previously-valid) representative of the same signature. Not constant time --
// this is test code operating on public data.
static void
negate_matrix_mod_2N(scalar_mtx_2x2_t mat, int backtracking)
{
    const int N = SQIsign_response_length + HD_extra_torsion - backtracking;
    scalar_t twoN;
    memset(twoN, 0, NWORDS_ORDER * sizeof(digit_t));
    twoN[0] = 0x1;
    multiple_mp_shiftl(twoN, N, NWORDS_ORDER);

    for (int i = 0; i < 2; i++) {
        for (int j = 0; j < 2; j++) {
            scalar_t neg;
            mp_sub(neg, twoN, mat[i][j], NWORDS_ORDER); // 2^N - entry
            mp_mod_2exp(neg, N, NWORDS_ORDER);          // entry==0 -> 0
            mp_copy(mat[i][j], neg, NWORDS_ORDER);
        }
    }
}

static int
matrices_equal(const scalar_mtx_2x2_t a, const scalar_mtx_2x2_t b)
{
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++)
            if (mp_compare(a[i][j], b[i][j], NWORDS_ORDER) != 0)
                return 0;
    return 1;
}

// Test 1 & 2: honest signature verifies, its negation is rejected, and the
// negated matrix re-canonicalizes back to the honest one (so negation really was
// the only ambiguity, and the canonicalization is idempotent on honest output).
static int
test_negation_rejected(void)
{
    int ok = 1;
    public_key_t pk;
    secret_key_t sk;
    signature_t sig, sig_neg;
    const unsigned char msg[32] = { 0 };

    public_key_init(&pk);
    secret_key_init(&sk);

    protocols_keygen(&pk, &sk);
    protocols_sign(&sig, &pk, &sk, msg, sizeof(msg));

    // 1. honest signature must verify
    if (!protocols_verify(&sig, &pk, msg, sizeof(msg))) {
        printf("  FAIL: honest signature did not verify\n");
        ok = 0;
    }

    // 2. build the negated signature (identical except for the matrix)
    memcpy(&sig_neg, &sig, sizeof(signature_t));
    negate_matrix_mod_2N(sig_neg.mat_Bchall_can_to_B_chall, (int)sig_neg.backtracking);

    // the honest matrix must already be canonical, i.e. actually changed by
    // negation (otherwise the test below is vacuous)
    if (matrices_equal(sig.mat_Bchall_can_to_B_chall, sig_neg.mat_Bchall_can_to_B_chall)) {
        printf("  FAIL: negation left the matrix unchanged (unexpected)\n");
        ok = 0;
    }

    // the negated (previously-valid) signature must now be rejected
    if (protocols_verify(&sig_neg, &pk, msg, sizeof(msg))) {
        printf("  FAIL: negated signature was accepted (malleability not fixed!)\n");
        ok = 0;
    } else {
        printf("  OK: negated signature rejected\n");
    }

    // re-canonicalizing the negated matrix must restore the honest one
    canonicalize_basis_change_matrix(sig_neg.mat_Bchall_can_to_B_chall, (int)sig_neg.backtracking);
    if (!matrices_equal(sig.mat_Bchall_can_to_B_chall, sig_neg.mat_Bchall_can_to_B_chall)) {
        printf("  FAIL: canonicalize(negate(M)) != M\n");
        ok = 0;
    } else {
        printf("  OK: canonicalize(negate(M)) == M\n");
    }

    // canonicalization is idempotent on honest output
    canonicalize_basis_change_matrix(sig.mat_Bchall_can_to_B_chall, (int)sig.backtracking);
    if (!protocols_verify(&sig, &pk, msg, sizeof(msg))) {
        printf("  FAIL: honest signature broke after re-canonicalization\n");
        ok = 0;
    }

    public_key_finalize(&pk);
    secret_key_finalize(&sk);
    return ok;
}

// Test 3: many honest signatures over distinct messages all verify.
static int
test_many_honest(int count)
{
    int ok = 1;
    public_key_t pk;
    secret_key_t sk;
    signature_t sig;
    unsigned char msg[32] = { 0 };

    public_key_init(&pk);
    secret_key_init(&sk);
    protocols_keygen(&pk, &sk);

    for (int i = 0; i < count; i++) {
        // distinct message per iteration
        for (int b = 0; b < 4; b++)
            msg[b] = (unsigned char)((unsigned)i >> (8 * b));

        protocols_sign(&sig, &pk, &sk, msg, sizeof(msg));
        if (!protocols_verify(&sig, &pk, msg, sizeof(msg))) {
            printf("  FAIL: honest signature %d did not verify\n", i);
            ok = 0;
            break;
        }
        if ((i + 1) % 100 == 0)
            printf("  ... %d/%d honest signatures verified\n", i + 1, count);
    }

    public_key_finalize(&pk);
    secret_key_finalize(&sk);
    return ok;
}

int
main(int argc, char *argv[])
{
    uint32_t seed[12] = { 0 };
    int iterations = 20; // default kept small so this runs quickly under ctest
    int help = 0;
    int seed_set = 0;

    for (int i = 1; i < argc; i++) {
        if (!help && strcmp(argv[i], "--help") == 0) {
            help = 1;
            continue;
        }
        if (!seed_set && !parse_seed(argv[i], seed)) {
            seed_set = 1;
            continue;
        }
        if (sscanf(argv[i], "--iterations=%d", &iterations) == 1) {
            continue;
        }
    }

    if (help || iterations <= 0) {
        printf("Usage: %s [--iterations=<iterations>] [--seed=<seed>]\n", argv[0]);
        printf("Signs <iterations> honest messages (default 20) and checks that\n"
               "negated signatures are rejected.\n");
        return 1;
    }

    if (!seed_set) {
        randombytes_select((unsigned char *)seed, sizeof(seed));
    }
    print_seed(seed);

#if defined(TARGET_BIG_ENDIAN)
    for (int i = 0; i < 12; i++) {
        seed[i] = BSWAP32(seed[i]);
    }
#endif

    randombytes_init((unsigned char *)seed, NULL, 256);

    printf("\nCanonical matrix encoding regression test\n");
    printf("[1/2] negation rejection\n");
    int ok = test_negation_rejected();
    printf("[2/2] %d honest signatures\n", iterations);
    ok &= test_many_honest(iterations);

    if (!ok) {
        printf("\nSome tests failed!\n");
    } else {
        printf("\nAll tests passed!\n");
    }
    return (!ok);
}
