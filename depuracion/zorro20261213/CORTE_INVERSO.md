# Ratón, Leonas, Cigarras y Vicuñas · Corte del árbol de una marca

17 de diciembre de 2026 · C166, B157 y A156 · [Detector](DETECTOR_TECHO.md) · [Evidencia](evidencia_corte_inverso.txt)

En los positivos usar T(x)=x/2 en pares y (3x+1)/2 en impares, prolongado tras 1. La primera marca exterior al techo M es el primer índice n detectado en una fecha i≥0 con cₙ=24n+17>M y Tⁱ(x) igual a 36n+26 o 108n+80. Dos pasos después se visita 27n+20.

## Una búsqueda que certifica el mínimo

Fijar M<cₙ. Partir de las dos entradas, en profundidad 0. De cada y retroceder a 2y y, sólo si y≡2 módulo 3, a (2y−1)/3. Descartar cualquier candidato mayor que 5cₙ o que sea él mismo entrada de una marca de precio >M. En profundidad h queda exactamente el conjunto de u con primera marca n en fecha h y con Tʲ(u)≤5cₙ para 0≤j≤h. Que el conjunto no sea vacío se llama aquí Rastro(M,h,n).

Si la búsqueda se vacía a más tardar en profundidad h, todo 1≤x≤M de primera marca n figura en los niveles anteriores a h. En efecto, si la fecha i fuera ≥h, entonces desde x hasta la entrada en i todos los valores serían ≤5cₙ. Basta aplicar [BosqueEventos.acotar](BosqueEventos.lean) al techo cₙ−1, que tampoco tuvo eventos antes de i. Así u=T^(i−h)(x) quedaría en el nivel h. Los orígenes hasta M enumerados forman, cuando los hay, toda una componente por el [detector](DETECTOR_TECHO.md). Su menor elemento es el mínimo buscado.

Siempre se acaba la búsqueda para n fijo. Una repetición antes de la primera entrada obligaría a una entrada anterior por determinismo. Las trayectorias de un rastro, incluida su entrada, tienen valores distintos en [1,5cₙ]. Incluso h=O(B(cₙ)) basta por la [longitud de segmentos sin repetición](LONGITUD_PREFIJOS.md). Para la ley límite importa una cota distinta, uniforme al variar n.

## Frecuencia de los árboles que siguen abiertos

Llamar Fondo(h,n) a que exista algún 0≤u≤5cₙ con T^(h+2)(u)=27n+20. Es condición necesaria para Rastro(M,h,n) simultáneamente para todo M<cₙ. Sea L≥1 entero, b=⌊5L/2ʰ⌋ y ρ=(1+√3)/(2√2)<31/32. Entonces

    #{n : cₙ≤L, Fondo(h,n)}
       ≤ 2ʰ + b Σ_{r : 2ʰ<10·3ʳ} binom(h,r)
       ≤ 2ʰ + 5√10 L ρʰ.

En efecto, elegir un u para cada n. Los elegidos son distintos, pues T^(h+2)(u) determina n. Reservar 2ʰ plazas para los pequeños. Si u≥2ʰ y r es el número de impares de los primeros h pasos, se tiene

    2ʰ Tʰ(u) < 3ʳ(u+2ʰ) ≤ 2·3ʳ u,     u≤5cₙ<5Tʰ(u).

En consecuencia 2ʰ<10·3ʳ. Cubrir el resto hasta 5L con b períodos completos de longitud 2ʰ. Cada período da la cola binomial indicada. Bajo bits uniformes, mayorar el indicador por √10·√(3ʳ/2ʰ) da la segunda desigualdad. Así, para h fijo y L creciente la fracción de índices que aún necesitan búsqueda tiene límite superior O(ρʰ).

[CorteInverso](CorteInverso.lean) verifica la reducción al último tramo, el criterio de completitud y la cota binomial entera. El [control](control_corte_inverso.py) coteja cada nivel inverso con itinerarios hacia delante para cₙ≤8192 y h≤16, con M=cₙ−1. Para 0≤n≤50000 quedan 500 rastros de profundidad 32, 35 de profundidad 64 y ninguno de profundidad 128 bajo esos techos respectivos. La desaparición en 128 sólo se afirma para la muestra.
