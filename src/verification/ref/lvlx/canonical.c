#include <verification.h>
#include <mp.h>
#include <hd.h>
#include <encoded_sizes.h>
#include <string.h>

// Sign-canonicalization of the signature basis-change matrix (SUF-CMA, ePrint
// 2026/1305). The entries live modulo 2^N, N = SQIsign_response_length +
// HD_extra_torsion - backtracking (the modulus they are reduced to when applied
// as scalars in matrix_scalar_application_even_basis()). M and -M (mod 2^N) verify
// identically, so the canonical form requires the leading non-zero entry (scanned
// [0][0],[0][1],[1][0],[1][1]) to lie in [0, 2^(N-1)).
//
// GCC's -O3 -Wstringop-overflow wrongly flags the in-bounds per-entry reads below
// (it fuses them and checks against one entry's size); it is demoted at link scope
// in .cmake/flags.cmake, with the #pragma here for plain -O3 builds.
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wstringop-overflow"
#endif

// Returns an all-ones mask if the leading non-zero entry has bit N-1 set (matrix
// not canonical, must be negated), 0 otherwise. Constant time in the entries, so
// shared by signer and verifier. Assumes every entry is already reduced mod 2^N.
static digit_t
noncanonical_sign_mask(const scalar_mtx_2x2_t mat, int backtracking)
{
    const int N = SQIsign_response_length + HD_extra_torsion - backtracking;
    const unsigned int wbit = (unsigned int)(N - 1) >> LOG2RADIX;   // word holding bit N-1
    const unsigned int bbit = (unsigned int)(N - 1) & (RADIX - 1);  // bit index within that word

    // Scan order [0][0],[0][1],[1][0],[1][1]; nzX all-ones iff entry non-zero, tX all-ones iff bit N-1 set
    digit_t nz0 = (digit_t)mp_is_zero(mat[0][0], NWORDS_ORDER) - (digit_t)1;
    digit_t nz1 = (digit_t)mp_is_zero(mat[0][1], NWORDS_ORDER) - (digit_t)1;
    digit_t nz2 = (digit_t)mp_is_zero(mat[1][0], NWORDS_ORDER) - (digit_t)1;
    digit_t nz3 = (digit_t)mp_is_zero(mat[1][1], NWORDS_ORDER) - (digit_t)1;

    digit_t t0 = (digit_t)0 - ((mat[0][0][wbit] >> bbit) & (digit_t)1);
    digit_t t1 = (digit_t)0 - ((mat[0][1][wbit] >> bbit) & (digit_t)1);
    digit_t t2 = (digit_t)0 - ((mat[1][0][wbit] >> bbit) & (digit_t)1);
    digit_t t3 = (digit_t)0 - ((mat[1][1][wbit] >> bbit) & (digit_t)1);

    // Select the top bit of the first non-zero entry in scan order.
    digit_t mask = (nz0 & t0) | (~nz0 & nz1 & t1) | (~nz0 & ~nz1 & nz2 & t2) |
                   (~nz0 & ~nz1 & ~nz2 & nz3 & t3);
    return mask;
}

// Returns 1 if the matrix is in canonical sign form (leading non-zero entry
// < 2^(N-1)), 0 otherwise. Used by the verifier.
int
basis_change_matrix_is_canonical(const scalar_mtx_2x2_t mat, int backtracking)
{
    return noncanonical_sign_mask(mat, backtracking) == 0;
}

// Rewrite the basis change matrix into its canonical sign form (constant time):
// if the leading non-zero entry is >= 2^(N-1), negate all four entries modulo
// 2^N. Used on the signer side before serialization.
void
canonicalize_basis_change_matrix(scalar_mtx_2x2_t mat, int backtracking)
{
    const int N = SQIsign_response_length + HD_extra_torsion - backtracking;
    const digit_t mask = noncanonical_sign_mask(mat, backtracking);

    // twoN = 2^N
    scalar_t twoN;
    memset(twoN, 0, NWORDS_ORDER * sizeof(digit_t));
    twoN[0] = 0x1;
    multiple_mp_shiftl(twoN, N, NWORDS_ORDER);

    for (int i = 0; i < 2; i++) {
        for (int j = 0; j < 2; j++) {
            scalar_t neg;
            mp_sub(neg, twoN, mat[i][j], NWORDS_ORDER); // 2^N - entry  (entry in [0, 2^N])
            mp_mod_2exp(neg, N, NWORDS_ORDER);          // maps the entry==0 case (2^N) back to 0
            // Select the negated value iff mask is all-ones, else keep the entry.
            select_ct(mat[i][j], mat[i][j], neg, mask, NWORDS_ORDER);
        }
    }
}

#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic pop
#endif
