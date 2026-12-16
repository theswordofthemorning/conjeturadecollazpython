# Ratón, Leonas, Cigarras y Vicuñas · Etiquetas en el primer regreso

16 de diciembre de 2026 · C78, B69 y A68 · [Primer regreso](BIYECCION_RETORNO.md) · [Fecha propia](RELOJ_FUENTE.md) · [Control](PLAZOS_EXTERIORES.md) · [Evidencia](evidencia_regreso_total.txt)

## Fórmula al plazo de seis quintos

Se usa T en positivos, a/2 para pares y (3a+1)/2 para impares, continuando tras 1. Sea S(H,X) la unión de los terminales alcanzables por [bajadas](HUELLAS_PREFIJO.md#cadenas-decrecientes) desde Tⁱ(X) con 0≤i≤H. Escribir S(X)=S(0,X).

Sea s>1 un terminal, l su índice distinguido, X=xₗ=9l+2, F(s)=36n+27, d=ν₂(s+1)−2. Desde X, la primera fecha positiva de vuelta a dos módulo nueve es t y el valor es Z=27n+20. Para h≥13, L=2ʰ⁺¹, si el [código](INDUCCION_IMPARES.md#códigos-elegidos) V(l) es menor que 2L y H≥⌊6h/5⌋, entonces

    S(H,X) = {s} ∪ S(máx(0,H−t), Z).

No se exige que Z tenga índice admitido. La fórmula conserva todas las etiquetas y por tanto los cruces. No asegura que el regreso haya ocurrido en el plazo. [RegresoTrece.comprimir](RegresoTrece.lean) prueba el enunciado completo.

## Antes y después del regreso

Usar c=24n+17 y w=18n+13, con T(w)=Z. Hasta antes de d sólo se tiene s. En d se tiene exactamente {s} ∪ S(w).

- Si s=6l+1, desde la fecha d los valores son c, 2w, w y Z. En c≡1 módulo 4 y en 2w no hay novedad. En fecha t=d+3 se han reunido {s} y S(Z), pues R desde Z llega a w.
- Si s=3l, desde d los valores son 2c+1, 72n+53, 4Z, 2Z y Z. El primero es 16(3n+2)+3. La [identidad de esa rama](FechasTerminales.lean) da en la fecha siguiente la unión de sus hojas con S(T(w)). En las tres transiciones restantes tampoco hay novedad. Se tiene {s} ∪ S(Z) desde d+1 hasta t=d+4.

Tras t basta concatenar el prefijo desde Z. [EtiquetasRegreso.una, dos y despues](EtiquetasRegreso.lean) prueban también los casos anteriores al regreso para plazos arbitrarios. Para H≥t no se necesita condición de altura.

## El margen y su límite

Para h≥20 se cumple H≥d+1. Si H<d+3 sólo cabe h=29 y, por tamaño y congruencias, d=33 con s=2³⁵−1. En ese caso w≡1 módulo 4 y S(w)=S(Z). La ida usa la ausencia de novedad y la vuelta la bajada R. [RegresoQuinto](RegresoQuinto.lean) lo verifica.

Para 13≤h≤19 basta revisar H<d+3. Por el [máximo propio](PLAZO_FUENTE.md) se tiene ⌊6h/5⌋−2≤d≤⌊6h/5⌋ y el factor impar v de s+1 es a lo sumo 27. En todos los casos posibles s=6l+1 y w≡1 módulo 4. [RegresoTrece.tabla y borde](RegresoTrece.lean) usan una tabla de residuos validada en el núcleo.

**En h=12 el enunciado falla.** Tomar k=2427, X=yₖ=196607, s=131071, d=15, H=14 y t=18. El conjunto izquierdo sólo contiene s. Desde Z=96855122 se baja por R a 64570081 y dos veces por D a 48427561 y 36320671. Este último es terminal y está ausente a fecha 14. [RegresoTrece.doce](RegresoTrece.lean) verifica el contraejemplo. El control numérico de esta frontera usa H=14, por separado de las tablas históricas con H=12.
