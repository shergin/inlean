//! The C math library functions Lean's `Float` and `Float32` call directly, under their C
//! names.

macro_rules! unary {
    ($($double:ident $single:ident $method:ident),*) => {
        $(
            #[inline(always)]
            pub fn $double(x: f64) -> f64 {
                x.$method()
            }

            #[inline(always)]
            pub fn $single(x: f32) -> f32 {
                x.$method()
            }
        )*
        const UNARY: &[&str] = &[$(stringify!($double), stringify!($single)),*];
    };
}

unary!(
    sin sinf sin, cos cosf cos, tan tanf tan, asin asinf asin, acos acosf acos, atan atanf atan,
    sinh sinhf sinh, cosh coshf cosh, tanh tanhf tanh, asinh asinhf asinh, acosh acoshf acosh,
    atanh atanhf atanh, exp expf exp, exp2 exp2f exp2, log logf ln, log2 log2f log2, log10 log10f log10,
    sqrt sqrtf sqrt, cbrt cbrtf cbrt, ceil ceilf ceil, floor floorf floor, round roundf round,
    fabs fabsf abs
);

#[inline(always)]
pub fn pow(x: f64, y: f64) -> f64 {
    x.powf(y)
}

#[inline(always)]
pub fn powf(x: f32, y: f32) -> f32 {
    x.powf(y)
}

#[inline(always)]
pub fn atan2(y: f64, x: f64) -> f64 {
    y.atan2(x)
}

#[inline(always)]
pub fn atan2f(y: f32, x: f32) -> f32 {
    y.atan2(x)
}

/// Whether this module has the C function `name`.
pub(crate) fn has(name: &str) -> bool {
    UNARY.contains(&name) || matches!(name, "pow" | "powf" | "atan2" | "atan2f")
}
