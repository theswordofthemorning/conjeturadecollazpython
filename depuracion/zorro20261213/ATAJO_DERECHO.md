# Ratón, Leonas, Cigarras y Vicuñas · Dos primeras fechas distintas

17 de diciembre de 2026 · C157, B148 y A147 · [Fecha elegida](FECHA_ELEGIDA.md) · [Margen](DEMORA_LOGARITMICA.md) · [Evidencia](evidencia_atajo_derecho.txt)

## Resultado

**Para cada N≥1 hay infinitos índices derechos elegidos p con primer descenso en la red en fecha 1 y primera hoja de código menor en su propio prefijo en fecha N.** La separación también ocurre en alturas h arbitrariamente grandes con fallo del criterio propio hasta h+⌊log₂ h⌋−6 inclusive.

Se usa T sobre positivos, a/2 en pares y (3a+1)/2 en impares, incluso tras 1. Los lados xⱼ=9j+2 e yⱼ=81j+20 tienen códigos 2j y 2j+1. Se parte de yₚ y w=2p+1. Las bajadas P, D, R, V de la [lista](LISTA_TERMINALES.md) no consumen fechas. Comparamos dos preguntas, para todos los plazos naturales H.

- [Menor](INDUCCION_IMPARES.md) pide llegar por la red a un código elegido inferior a w. Se admiten todos los lados de índices 0…p, incluso xₚ, y fechas 0…H en cada uno. Dos lados se enlazan al compartir una hoja. Aquí el límite es siempre L=p+1.
- [D(w,H)](PRIMER_CODIGO.md) pide que alguna de las hojas de yₚ a fechas 0…H tenga código distinguido inferior a w.

Para N=0 el segundo criterio implica ya el primero a fecha cero. Por eso se exige N positivo en el enunciado con primer descenso en red a fecha 1.

## Un ejemplo comprobable a mano

Tomar p=39. La única hoja de y₃₉=3179 es 2119, de código 79. En el lado menor y₂₃=1883, el primer paso da 2825. La bajada D desde 2825 da 2119. Ya hay descenso en la red. En el prefijo de 3179, el primer código menor aparece en fecha 21. Entonces T²¹(3179)=809, desde donde se alcanza la hoja 303 de código 23. El [control](control_atajo_derecho.py) comprueba además las 79 alternativas a 3179 en fecha cero.

## Un enlace desde un índice menor

Si p≡12 módulo 27, tomar q=(16p−3)/27. Es un índice elegido derecho menor porque q≡7 módulo 8. Se obtiene

    R(yₚ) = 54p+13,       T(y_q) = 72p+17,       D(72p+17) = 54p+13.

Aquí D aplicado a un solo valor denota la bajada (3a+1)/4. Basta compartir cualquier hoja de 54p+13. El [contacto por igualdad ordinaria](RACHA_INTERIOR.md#el-sitio-inicial) de cuatro pasos es compatible con este contacto por bajadas de un paso.

Más generalmente, sean a,u naturales con

    4p+1=3ᵃu,       27q+7=2^(a+2) u.

Entonces 27q+7≤16p+4 y q≡3 o 7 módulo 8. Como y_q+1=2^(a+1)·6u, se tiene T^(a+1)(y_q)=72p+17. [AtajoDerecho.atajo](AtajoDerecho.lean) da descenso para todo L>p y H≥a+1. La [fuente entrante](FUENTE_ENTRANTE.md) identifica también enlaces desde la izquierda.

## Por qué no se adelanta la red a fecha cero

En la construcción de [bloques](FECHA_ELEGIDA.md), antes de la fecha N toda hoja t cumple 27w≤t+14. Si N>0, en particular t≥54p+13 en fecha cero. Esta sola condición a fecha cero basta para el aislamiento.

En efecto, un origen b admitido es 2 módulo 9 y b≤81p+20. Siempre admite R. Cada bajada a→c satisface 4c≤3a+1. Después de dos bajadas se está a lo sumo en (9b+7)/16, estrictamente por debajo de 54p+13. Para alcanzar t en una bajada, P y V son demasiado pequeñas. R obliga a b=81p+20 y t=54p+13. Si se usa D, b queda fijado por 3b+1=4t. Para t=54p+13 esto exigiría b=72p+17, que es 8 módulo 9. Por tanto dos orígenes admitidos que comparten t con yₚ a fecha cero son el mismo valor. Ningún camino a un código inferior puede siquiera salir. [AislamientoCero.exacto](AislamientoCero.lean) formaliza también los caminos de varios enlaces.

## Compatibilidad con la fecha prescrita

La [construcción por congruencias](ParametrosCodigo.lean) admite **toda progresión p=p₀+3ᶜm** con p₀,c naturales. Para N=3k+r, 0≤r≤2, sustituir la primera congruencia por

    2^(r+3)·8ᵏ·t ≡ (27p₀+7)·3ʳ + 2^(r+1)   (mod 3^(r+3+c)).

El coeficiente sigue siendo invertible. La condición binaria para la salida se conserva. [FechaConAtajo.clases](FechaConAtajo.lean) da infinitos elegidos de cada progresión con primera fecha propia N, incluido N=0. Con p₀=12 y c=3, el aislamiento y el enlace en un paso prueban las dos fechas exactas para N>0.

Para cada a se puede prescribir también el enlace de plazo a+1. Partir de (p,q,u)=(12,7,49) en a=0. El paso (285p+71,190q+49,95u) aumenta a en uno. Con a fijo se puede sumar 108m a u, lo que suma 3^(a+3)m a p y 2^(a+4)m a q. Eso da una progresión compatible con todo N. El plazo a+1 es suficiente para ese enlace. Otros enlaces podrían anticiparlo.

## Comparación con la altura

En la [familia con multiplicador 17](DEMORA_LOGARITMICA.md) imponer m=12+27i. Se tiene 8⁴⁸⁶≡1 y 17·8²¹⁹≡199 módulo 2187, de donde p≡12 módulo 27. En el ajuste binario se reemplazan A y B por AB¹² y B²⁷. Se conservan sus residuos 1 módulo 16 y 17 módulo 32, respectivamente.

Para cada j≥0 resulta un i en [2ʲ,17·2ʲ). Entonces 1458·2ʲ≤h=658+1458i<2^(j+15), donde h es la altura binaria de p. La exclusión del código menor hasta h+8+j incluye h+⌊log₂ h⌋−6. [AlturaConAtajo.separacion](AlturaConAtajo.lean) reúne esa exclusión y la primera fecha exacta de la red.

## Reproducción

    python3 -B control_atajo_derecho.py --fecha 120 --exponente 8 --escala 10 --listas 2

Se contrastan 1089 pares (N,a) por inversas modulares, enumeración de ramas y lista. Para las escalas j=0…10 se busca i directamente y para j=0…2 se recorre además la lista, en una misma altura 10864. La [evidencia](evidencia_atajo_derecho.txt) separa la comprobación numérica de la prueba de Lean.
