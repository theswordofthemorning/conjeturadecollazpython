# Ratón, Leonas, Cigarras y Vicuñas · Fecha de la bifurcación propia

16 de diciembre de 2026 · C74, B65 y A64 · [Flechas](GRAFO_TERMINALES.md) · [Máximo de nivel](PLAZO_FUENTE.md) · [Primer regreso](BIYECCION_RETORNO.md) · [Evidencia](evidencia_reloj_fuente.txt)

## La fecha exacta

En positivos, T divide por dos al par y aplica (3a+1)/2 al impar, incluso tras 1. Se usan las [bajadas P, D, R y V](HUELLAS_PREFIJO.md#cadenas-decrecientes). Las fechas cuentan pasos de T. Una cadena de bajadas no consume fechas.

Fijar un terminal s>1, su [índice distinguido](AISLAMIENTO_RED.md#un-índice-distinguido-por-terminal) l y el origen X=xₗ=9l+2. La otra representación yₖ=81k+20 existe si l=9k+2. Hay un único n tal que F(s)=36n+27. Escribir

    s+1=2^(d+2) v,    v impar,    3^(d+2) v=36n+27,
    c=24n+17,         w=18n+13.

**La primera fecha desde X que permite alcanzar c por bajadas es d=ν₂(s+1)−2.** La equivalencia vale para todo plazo H≥0. La flecha de s en la red completa puede estar disponible antes gracias a otro lado. No se identifica la fecha propia con la primera visita global.

## Reloj restante

Al inicio tomar a=T(s). Si s=6l+1 se tiene X=a. Si s=3l se tiene X=2a+1. En ambos casos, con u=3v,

    a+1=2^d·2u,    12n+9=3^d u,    u impar.

Mientras quede al menos una fecha, a≡3 módulo 4. Para la segunda presentación se cumple T(2a+1)=2T(a)+1. Las igualdades se mantienen al restar uno al reloj y cambiar u por 3u. Con cero fechas restantes, a=c. En la segunda presentación se llega a c por V desde 2c+1, pues F(2c+1)=3F(s)≡1 módulo 4.

Con reloj restante positivo, 3(a+1)≤2(c+1). Para el valor a basta que a<c. Desde 2a+1, distinto de c por su residuo módulo 4, sólo caben R y V. Cualquiera de ellas deja un valor menor que c y todas las demás bajadas decrecen. Esto descarta incluso rutas indirectas anteriores. [RelojFuente.exacto](RelojFuente.lean) incluye el borde d=0.

## Todas las etiquetas hasta esa fecha

Sea S(H,X) la unión de los terminales alcanzables por bajadas desde las fechas 0 a H. Entonces

    H<d     S(H,X)={s}
    H=d     S(H,X)={s} ∪ S(0,w).

Para el valor a del reloj restante se cumple F(a)=36n+27. Si a≡3 módulo 4 sólo cabe R, que mantiene F. La hoja terminal con ese F es única. Para el valor 2a+1 vale S(0,2a+1)=S(0,a) siempre que a sea impar y F(a)≡3 módulo 4. El paso V da el valor a. Si también cabe R, conduce a 2b+1 donde R de a conduce a b, impar con F(b)=F(a). Basta inducir sobre a. En la fecha final se usa la descomposición de c por R y D. [HojasFuente.prefijo](HojasFuente.lean) formaliza estas igualdades. No se requiere que w introduzca una hoja diferente.

Por ejemplo, s=7 tiene l=1, X=11 y d=1. La fecha siguiente da c=17 y w=13, con terminal 1. Para s=27, l=9 y X=83 ya se alcanza c=41 en fecha cero. Los pasos hasta el primer regreso efectivo a la clase de X se cuentan [por separado](BIYECCION_RETORNO.md#las-tres-ramas).
