# Ratón y Leonas · Una obstrucción para todas las rachas y todos los visitantes

15 de diciembre de 2026 · [Rama de impares](RAMA_IMPAR.md) · [Tres sitios](TRES_SITIOS.md) · [Evidencia](evidencia_rachas_sin_tope.txt)

**En cada uno de los 6800 padres, fijar cualquier longitud s≥2 de entradas impares desde el paso 16. Más del 56,75 % de esa subfamilia, en densidad relativa, no tiene visitante menor en el centro ni en el derecho al paso 16+s, aunque al visitante se le dé todo el tiempo que necesite.** Esto también impide el certificado de tres sitios en cualquier paso anterior. La estimación es uniforme en el padre y en la longitud fijada.

La obstrucción anterior se refería a visitantes afines de paso 9·2^(16+s). Aquí m puede elegirse de nuevo en cada n, sin restricción de pendiente ni de reloj. La conclusión se refiere sólo a las posiciones indicadas del origen. Se permite que los mismos enteros se reúnan con menores después. Ningún positivo mantiene una racha infinita.

## Población y variables

Usar T(n)=n/2 para pares y (3n+1)/2 para impares. La reunión admite relojes independientes. Un visitante de y es un entero 0<m<n tal que Tʲ(m)=y para algún j≥0. Fijar un padre n=a+Mt, M=589824, t≥0. Escribir X=T¹⁶(n)=x+3ᵖt, p=2+w y w el número de entradas impares hasta ese corte. Las [filas de inicio](ramas_impares_20261215.jsonl) tienen 13≤p≤18.

Para el centro tomar Y=X, e=p. Para el derecho tomar Y=3X+2, e=p+1. La condición de s entradas impares es 2ˢ∣X+1 y fija una única clase de t módulo 2ˢ. Se incluyen rachas más largas. Como 2ˢ∣Y+1, el objetivo al corte es

    Yₛ = 3ˢ(Y+1)/2ˢ − 1.

El centro es 2 módulo 3. Su derecho es exactamente el valor de la segunda fórmula. Condicionar a la clase binaria no cambia el peso de ningún resto ternario de t. Las densidades se toman primero en esa clase, con s fijo. Se aplica el mismo argumento de [imagen pequeña](../revision20261209/VISITAS_SIN_TOPE.md) de los [tres sitios](TRES_SITIOS.md) para pasar de relojes fijos a todos los tiempos del visitante. La constante que encierra los destinos puede depender de s.

## 1. Por qué hace falta gastar todos los impares disponibles

Una palabra inversa de j pasos y v impares desde Yₛ tiene pendiente 2ʲ3^(e+s−v) en el parámetro de la clase de t módulo 2ˢ. La pendiente de n es M·2ˢ. Si v≤e+s y la del visitante es admisible, un encuentro con un menor contradice [RamaFinal](RamaFinal.lean), que verifica la identidad única en el centro y la ausencia de visitante en el derecho. En efecto, al incrementar el origen en M·2ˢ, se puede elevar esa palabra con el incremento entero 2ʲ3^(e+s−v), conservando el orden. Una pendiente mayor da sólo excepciones finitas por palabra.

Por tanto, para el recuento en densidad se pueden exigir más de e+s impares. En particular se puede detener la inversión justo al quitar s impares, y de nuevo al quitar e+s. En este último punto el reloj total J debe satisfacer J≥16+s+4. De lo contrario la pendiente 2ᴶ es estrictamente menor que M·2ˢ, y al elevar la misma palabra terminaría dando un menor de los prohibidos. El razonamiento también vale si en el representante inicial el inverso no era menor.

## 2. Los desvíos se cuentan con −1

En la primera parte de la inversión separar los bloques sin pares que siguen exactamente la racha hacia atrás. Si se retiran primero s−i de esos bloques, se está en Yᵢ. Para i=0 queda la rama directa. Para i>0 la próxima inversión comienza por al menos un par. Deshacer desde ahí i impares, terminando justo en el último y contando r pares intercalados. Al acabar se obtiene

    U = 2ʳ(Y+1) − z.

El entero z se obtiene aplicando las mismas inversas al punto −1 y tomando la magnitud. En efecto Yᵢ y −1 son congruentes módulo 3ⁱ. Cada inversión par duplica la diferencia y cada impar la multiplica por 2/3. Al deshacer un impar con divisibilidad disponible para el positivo también la hay para el negativo. La diferencia final es 2ʳ(Y+1).

En magnitudes negativas el mapa hacia delante es F(z)=z/2 en pares y (3z−1)/2 en impares. Hacia atrás, una inversión par duplica z y la impar da (2z+1)/3. Después de la primera duplicación se está por encima de uno y cada inversión legal mantiene esa desigualdad. La magnitud terminal z es impar y su **primera llegada** a 1 por F es a los i+r pasos. Por determinismo, z identifica el camino entero y ambos recuentos, incluso al variar i. Una inversión impar no aumenta la magnitud, luego z≤2ʳ. Es la razón por la que sumar sobre todas las duraciones de desvío cuesta una cantidad finita.

La rama directa equivale a (z,i,r)=(1,0,0). En ambos casos U tiene pendiente 2ʳ3ᵉ en t. La condición binaria sobre t ya se ha fijado y no se paga de nuevo al determinar las cifras ternarias.

## 3. Una cuenta finita que cubre todas las longitudes

Quedan e impares hasta agotar el factor de tres. Para cada objetivo y desvío, continuar las inversiones desde U, empezando el contador j en r. El nodo con f impares aún disponibles tiene pendiente 2ʲ3ᶠ en t. Por el apartado 1, al llegar a f=0 se tiene j=16+l con l≥4, porque el reloj físico hasta ahí es s+j.

A partir de ese nodo se aplica el [potencial de los tres sitios](TRES_SITIOS.md#techo-aun-sin-límite-de-reloj-del-visitante) con una diferencia. Se suman **todos** los primeros cruces, desde la primera cifra nueva. Se cuentan hasta 240 pasos y se agrega el potencial de lo abierto. En particular cada nodo de llegada admite la cota simple 81·4^(−l). En los nodos con f>0 se detiene el cálculo si j+f≥28 y se usa la cota 81·4^(16−j)(4/15)^f, sumando todas las continuaciones de pares permitidas. Se excluye el múltiplo de 3 que ya no puede invertir ningún impar. Todas las cotas numéricas de la tabla se redondean por exceso en unidades de 10^(−12).

Usar también la cota simple de continuación desde U para todos los desvíos con r≥12. El coste de cada uno es a lo sumo

    81·4¹⁶(4/15)ᵉ · 4^(−r).

Para r<24 hay 5612 desvíos distintos y 43 de ellos tienen r<12. Para r≥24 hay a lo sumo 2^(r−1) magnitudes impares posibles por r, sumando **todas** las longitudes i. En particular

    Σ_{desvíos con r≥12} 4^(−r)
       ≤ Σ_{12≤r<24} cantidad(r)·4^(−r) + 2^(−24)
       = 38934437 / 17592186044416.

Se han permitido incluso i>s. Para cada s concreto se incluye así todo lo que puede aparecer, sin un factor por s para los pasos que sólo deshacen la racha directa. Se suman las dos cotas, centro y derecho, sin descontar posibles solapes. La mayor de las 6800 cotas es 432443898951/10¹² en el padre 355483. La densidad restante supera 56,75 %. Por [la conservación del criterio](TresSitios.lean), si antes hubo una visita al centro o dos a los lados, en el corte final tiene que haber al menos una al centro o al derecho. Esto completa la demostración.

## Alcance adicional

En la subfamilia que tiene exactamente s impares y luego un par, se conserva la misma cota. La condición adicional es binaria y deja inalterados todos los restos ternarios usados. En el paso 17+s tampoco se obtiene más cobertura por los tres sitios. El nuevo centro es Yₛ/2 para Y=X y el nuevo derecho es (3Yₛ+2)/2. Ambos son 1 módulo 3, así que sólo reciben último paso par. El reloj cero no sirve, porque X≥n por la pendiente de los padres en pie, y (3/2)ˢ≥9/4. Toda visita con reloj positivo devuelve una visita a uno de los dos sitios anteriores. El paso siguiente, en cambio, ya depende de las condiciones de salida.

La densidad en cada padre de quienes carecen de certificado hasta 16+s es por lo menos 0,5675·2^(−s). La clase de longitud al menos s tiene precisamente ese factor binario 2^(−s). Esto da una obstrucción en cada uno de los padres para cualquier número finito de cortes, incluso dejando libres los tiempos de los visitantes. La cota sobre todos los padres tiende a cero al crecer s. No se deduce que quede un solo origen fuera para siempre.

## Pruebas y controles

[RachasSinTope.lean](RachasSinTope.lean) verifica el tamaño de la magnitud, la unicidad de los dos contadores del primer regreso, las igualdades de traslado y la cota aritmética para el control hacia delante. Las cuentas de densidad y el encadenamiento son una prueba escrita con un certificado numérico externo a Lean.

[El cálculo](rachas_sin_tope.py) genera las inversas de −1 por bloques y explora las de U por pasos individuales. [El control de primeras llegadas](negativas_adelante.cpp) recorre los impares entre 3 y 2²³ hacia delante. Durante cada inversión impar de un desvío la magnitud previa a la inversión es al menos 2, luego el factor es a lo sumo 5/6. Por tanto 2²³(5/6)^88<1 excluye 88 impares con menos de 24 pares. El [segundo cálculo](contraste_rachas.py) invierte U por bloques, coteja cada una de las seis cantidades por padre y sustituye la propagación de masas por una resta binomial. Para s inversiones impares, el primer cruce sólo puede estar en d=⌊log₂3^(s+2)⌋−l. Del total de palabras que terminan en impar se restan las extensiones de cada primer cruce anterior. El potencial que queda abierto es el inicial menos el consumido en los cruces.

Con las dependencias de RamaFinal y PuenteFases compiladas y padres18.txt de la [rama impar](RAMA_IMPAR.md) en el directorio temporal, ejecutar

    lean RachasSinTope.lean
    python3 -B rachas_sin_tope.py --ruta . --salida "$directorio/rachas.txt" --corte 24 --profundidad 240
    g++ -O3 -std=c++17 -Wall -Wextra negativas_adelante.cpp -o "$directorio/negativas"
    "$directorio/negativas" > "$directorio/negativas.txt"
    python3 -B contraste_rachas.py --lab "$directorio"

[Conteos, huella, contraste y axiomas](evidencia_rachas_sin_tope.txt).

[La suma por niveles](NIVELES_SIN_TOPE.md) extiende esta cota a cualquier distancia finita. [Las salidas](SALIDAS_LARGAS.md) permiten al origen continuar hasta media longitud de racha después del primer par, contando ese par.
