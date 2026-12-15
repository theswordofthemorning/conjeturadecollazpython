# Ratón y Leonas · Cuánto puede valer 9m−8n

15 de diciembre de 2026 · [Cinco progresiones](CINCO_EXTREMOS.md) · [Exclusión de fechas anteriores](MINIMOS_EXTREMOS.md) · [Prueba de la cota](CotaTermino.lean)

**Si la primera visita afín exige un único menor de reloj H+3 en toda la progresión, el peso w del origen hasta H acota c=9m−8n.**

    −8w−17 ≤ 3c ≤ 8w.

Esto da una lista finita independiente del tamaño de n al buscar con fecha limitada. Además c≡n módulo nueve y c≡3 módulo cuatro. En los plazos H≤42 basta que la propiedad se dé en un origen n≥378 para aplicarle la cota.

## Cómo acortar al visitante

Usamos T en positivos con paso x/2 en pares y (3x+1)/2 en impares, continuando tras 1. El peso wᵢ cuenta los impares de las primeras i entradas. Llamar [Forzada](PrimeraExtrema.lean) a la primera visita F en H con único par admisible (m,H+3). Llamar [Serie](ResiduosExtremos.lean) a la misma propiedad para todo par n+9·2ᴴt, m+2^(H+3)t con t natural.

Para un solo origen con Forzada, ni n hasta H ni m hasta H+3 bajan de su valor inicial. Un descenso de n en i≤H da F por reloj cero, pues 3^wᵢ(n)·n≤2ⁱTⁱ(n) obliga a 3^wᵢ(n)<2ⁱ. Si ocurre en H contradice la unicidad. Para el menor, quitar sus primeras i>0 entradas dejaría el visitante Tⁱ(m) de reloj H+3−i. Si v=wᵢ(m), el coste restante es admisible exactamente cuando

    2^(H+3−i)·3ᵛ ≤ 9·2ᴴ,    o equivalentemente    8·3ᵛ ≤ 9·2ⁱ.

Entonces Tⁱ(m)≥n para impedir el recorte. En particular un descenso de m es imposible. Véase [RecorteVisitante](RecorteVisitante.lean).

Al imponer Serie se obtiene para **cada prefijo** hasta la reunión

    3^wᵢ(n)≥2ⁱ,    8·3^wⱼ(m)≥9·2ʲ para j>0.

De fallar la primera, habría un descenso del origen al levantar el índice lo suficiente. De fallar la segunda, el visitante recortado crecería más despacio que el origen y acabaría por ser menor. En j=2 se necesitan dos impares, de donde m≡3 módulo 4. Las mismas progresiones permiten prolongar el tramo sin descenso tantos pasos como se desee. Para K dado se fija el índice que hace múltiplo de 2ᴷ al sitio común más uno. Los dos recorridos leen entonces K impares adicionales. La subprogresión puede depender de K.

## El término constante

Para cualquier camino desde x poner Uᵢ=2ⁱTⁱ(x) y Vᵢ=3^wᵢ(x). Se tiene Uᵢ≥Vᵢx. Una entrada par conserva U y V. Una impar multiplica ambos por tres y añade 2ⁱ a U. En el origen, el incremento de U/V por un impar es a lo sumo 1/3. Para m es a lo sumo 8/27 salvo en la primera entrada, donde vale 9/27. Así,

    n ≤ U_H(n)/V_H(n) ≤ n+w/3,
    m ≤ U_(H+3)(m)/V_(H+3)(m) ≤ m+(8(w+2)+1)/27.

El cociente central de la segunda línea vale 8/9 del cociente central de la primera en el encuentro, pues los pesos son w+2 y w. Multiplicar por 27 y usar los extremos opuestos da la cota anunciada. [SerieExtrema](SerieExtrema.lean) y [CotaTermino](CotaTermino.lean) sólo requieren enteros.

## Pasar de un origen a todos sus levantamientos

Sea i≤H≤42, n≥378 y ningún descenso hasta i. Por los mismos incrementos y Uⱼ/Vⱼ creciente en sentido amplio,

    Uᵢ/Vᵢ−n ≤ wᵢ(n)·Uᵢ/(3n·Vᵢ),    26Uᵢ ≤ 27Vᵢn.

En efecto, antes de cada impar 2ʲ/Vⱼ≤Uⱼ/(nVⱼ) y wᵢ≤42≤n/9. Para cualquier pendiente D=2ʲ3ᵉ<9·2ⁱ se cumple 27D<26·9·2ⁱ. Basta multiplicar por 2^(42−i) y verificar los exponentes resultantes de 0 a 45, ya que j+e≤i+3. Si z visita el sitio en ese corte con pendiente D, entonces 9Vᵢz≤D·Tⁱ(n). Por las dos cotas, z<n.

Si hubiera una visita nueva al levantar el origen, [origenVisita](OrigenVisita.lean) la devuelve a su representante conservando el reloj y el peso. Si la pendiente es estrictamente menor que 9·2ⁱ, el párrafo anterior garantiza el orden. Si es igual, el orden se conserva al retirar el mismo desplazamiento. Así se descartan visitas previas y competidores en H. El visitante extremo se levanta con pendiente 2^(H+3).

En Lean 4.32.2 compilar [RecorteVisitante](RecorteVisitante.lean), [SerieExtrema](SerieExtrema.lean), [CotaTermino](CotaTermino.lean), [MargenCuarentaDos](MargenCuarentaDos.lean), [OrdenCuarentaDos](OrdenCuarentaDos.lean) e [IndividualExtrema](IndividualExtrema.lean) tras [los cinco restos](ResiduosExtremos.lean). La tabla de pendientes no usa axiomas. En `limites`, `despues` e `individual` aparecen propext, Classical.choice y Quot.sound. La cota lineal para Serie vale para todo H. Los límites 42 y 378 son suficientes para la equivalencia individual usada en este conteo.
