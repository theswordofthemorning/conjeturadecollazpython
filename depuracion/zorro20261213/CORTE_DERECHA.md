# Ratón, Leonas, Cigarras y Vicuñas · Fechas y peso del lado derecho

16 de diciembre de 2026 · [Entradas a la racha](RACHA_INTERIOR.md) · [Inducción por tres clases](TRES_CLASES_IZQUIERDA.md#inducción-simultánea) · [Cruce](cruce_racha_interior_20261216.jsonl) · [Evidencia](evidencia_racha_interior.txt)

**Para k≥43 y H≤31, el prefijo de y alcanza el corte de la inducción si y sólo si existe i≤H con 108·3^(Wᵢ)<2ⁱ.** Aquí Wᵢ cuenta las entradas impares de los i pasos desde y. Ambos criterios tienen la misma primera fecha. El umbral 43 es óptimo para ese intervalo de plazos.

Los contactos con otros prefijos se deciden por separado. En h=20 se pueden omitir las fechas interiores de la racha impar inicial, incluida la llegada al primer par, salvo el propio sitio de partida. Se puede omitir también el primer paso desde ese par.

## Fechas que conservan una primera reunión

T(n) vale n/2 en pares y (3n+1)/2 en impares, sobre enteros positivos y continuando tras 1. Sea k>0, x=9k+2, y=81k+20, s=v₂(y+1). Escribir zᵢ=Tⁱ(y). Un visitante A es 9l+2 para 0≤l≤k u 81l+20 para 0≤l<k. Así se incluye la reunión directa con x. Los dos relojes i y j recorren 0,…,H de manera independiente.

Para comprobar si existe una igualdad zᵢ=Tʲ(A), [FechasDerecha](FechasDerecha.lean) permite limitar el primer reloj a zᵢ≡2 módulo 3 y las opciones siguientes.

- i=0 o i≥s+2.
- 1≤i≤s, con j posible según los [umbrales](RACHA_INTERIOR.md#fechas-y-significado-de-una-entrada-nueva). Se requiere H≥i+22 para i=1, H≥i+28 para i=2 y H≥i+29 para i≥3.
- En la segunda opción, si H≤24, se exige además i=1, k impar y una de las dos primeras [familias](RACHA_INTERIOR.md#las-cuatro-familias) con j≤H.

En efecto, fijado A, tomar el menor i que tenga una coincidencia. Si i y j son positivos, los dos predecesores son distintos. Al menos uno es impar y el destino es 2 módulo 3. Si alguno de los relojes está en cero, el sitio inicial correspondiente ya es 2 módulo 3. En cambio zₛ es par y 2 módulo 3, luego zₛ₊₁ es 1 módulo 3. Dentro de la racha, la minimalidad de i exige una entrada nueva. Se obtiene así el filtro sin perder un primer encuentro. Se permiten fechas adicionales que podrían no dar encuentro.

## Primer cruce por peso

Hay corte propio si 12(zᵢ+1)≤x para algún 0≤i≤H. Para cualquier fecha se tiene

    3^(Wᵢ)(y+1) ≤ 2ⁱ(zᵢ+1).

Como y+1=9x+3, alcanzar el corte exige 108·3^(Wᵢ)<2ⁱ. Llamemos primer cruce a la primera fecha i que satisface esa desigualdad. Sea e=i−Wᵢ, el número de entradas pares. [MargenCorteDerecha](MargenCorteDerecha.lean) prueba para todo k y todo primer cruce

    2ⁱ(zᵢ+1) ≤ 3^(Wᵢ)(y+1+108e),
    12(zᵢ+1) ≤ x+12e.

La primera fórmula sigue por inducción. Al pasar por un impar, 2(T(n)+1)=3(n+1). Al pasar por un par, 2(T(n)+1)=n+1+1. En la fecha anterior r se tenía 2ʳ≤108·3^(Wᵣ), así que el incremento de la segunda operación se cubre añadiendo 108 dentro del paréntesis. Para la segunda fórmula, usar la desigualdad estricta del primer cruce y la integridad del sitio.

En particular, hay corte en el primer cruce si

    3^(Wᵢ)(36+1296e) ≤ (2ⁱ−108·3^(Wᵢ)) x.

Para i≤31, la mayor razón entre el término izquierdo y el coeficiente positivo de x es 23 288 276 061 / 5 077 565, en i=29 y Wᵢ=14. Basta k≥510. Lean certifica la desigualdad en ese rango y [verifica aparte](PesoCorteDerecha.lean) los primeros cruces de 43≤k<510. Para k=42, en i=29 se tiene Wᵢ=14, zᵢ=31 y 12(zᵢ+1)=384>380=x, sin corte anterior. Esto prueba la optimalidad. La [comprobación por enteros y fracciones](control_racha_interior.py) encuentra los fallos del primer cruce en k=1,14,18,42 hasta 31.

La equivalencia se refiere a la existencia hasta H y a la primera fecha. En una fecha posterior puede seguir cumpliéndose la desigualdad de peso cuando el sitio real ha vuelto a superar el corte. La [cota con e](MargenCorteDerecha.lean) sigue disponible para plazos mayores que 31.

## Qué exige ahora la inducción

Usar h=max(20,⌊log₂ k⌋) y H=⌊6h/5⌋. La [reducción en Lean](InduccionRacha.lean) mantiene la parte izquierda de la [inducción anterior](TRES_CLASES_IZQUIERDA.md#inducción-simultánea). Para la parte derecha, si x tiene apoyo se requiere probar la reunión eventual de x e y sólo cuando se cumplen conjuntamente estas condiciones.

1. k evita 12 módulo 27. En esa clase hay [contacto a cuatro pasos](RACHA_INTERIOR.md#el-sitio-inicial).
2. Ningún visitante coincide en las fechas conservadas.
3. Ningún zᵢ cumple el corte propio. Basta probar el corte en fechas que pasan la condición de peso.

En 20≤h≤26 dentro de la franja 2ʰ≤k<2^(h+1), la tercera condición equivale a 108·3^(Wᵢ)≥2ⁱ para todo i≤H. Es una aplicación del criterio de peso formalizado. El teorema de inducción general conserva la comprobación del valor real. Tanto la reunión de los casos restantes como las obligaciones izquierdas siguen abiertas.

## Alcance medido a 24 pasos

Se da un voto por k para cada fecha i. La columna inicial considera las 25 fechas, la siguiente exige zᵢ≡2 módulo 3 y la última añade la restricción de la racha. Las filas miden pares (k,i) que habría que consultar para certificar ausencia sin detener la búsqueda al primer éxito.

| Población | Fechas iniciales | Módulo 3 | Tras la racha |
|---|---:|---:|---:|
| Franja h=20 | 26 214 400 | 17 709 879 | 16 661 304 |
| Franja h=21 | 52 428 800 | 35 418 415 | 33 321 264 |
| Sólo falta apoyo en y, sin reunión, h=20 | 2 688 100 | 1 970 327 | 1 733 490 |

El plazo de la segunda fila se mantiene en 24 para cotejar el borde. En la primera franja, el ahorro adicional es exactamente la suma de s. Cada i entre 1 y 20 aporta 2^(20−i) índices, pues 81 es impar y hay una clase módulo 2ⁱ. El único k con s≥20 es 1 902 971 y tiene s=20. En la segunda franja, el único k con s≥21 es 2 951 547 y tiene s=22. A la suma de s se le resta la fecha conservada de 3 835 215.

En h=20 hay 107 762 índices sin contacto derecho ni reunión directa. Ninguno pasa la condición de peso en las primeras 25 fechas. Entre ellos, 107 524 tienen apoyo izquierdo y los otros 238 carecen de ambos apoyos. El [cruce por fecha](cruce_racha_interior_20261216.jsonl) se condiciona a los 107 524, con el mismo índice en las dos columnas. El ahorro adicional es de 236 837 fechas. Las cuentas dejan inalterado el número de casos pendientes. El [filtro de la fecha s+2](CONSULTA_SALIDA.md#conteos-con-plazo-fijo) mantiene los mismos índices y distingue ambas ramas de llegada.

## Reproducción

Preparar [los objetos y las dos salidas del control anterior](RACHA_INTERIOR.md#reproducción) y el a20.txt de [la inducción simultánea](INDUCCION_AISLADAS.md#controles-y-reproducción). Desde esta carpeta, con D incluido en LEAN_PATH, ejecutar

    lean --version
    for f in FechasDerecha InduccionRacha MargenCorteDerecha PesoCorteDerecha
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    python3 -B control_racha_interior.py --contar "$D/a20.txt" "$D/sitios20.txt" "$D/cruce_racha.jsonl"
    cmp "$D/cruce_racha.jsonl" cruce_racha_interior_20261216.jsonl

[La evidencia](evidencia_racha_interior.txt) guarda los axiomas, controles de borde, tablas por fecha y huellas. El control coteja el conjunto completo de 107 762 índices con las filas de la inducción simultánea y recalcula las órbitas en Python.
