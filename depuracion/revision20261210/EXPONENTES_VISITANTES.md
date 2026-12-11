# Vicuñas. Una franja de exponentes produce visitantes a distancia creciente

Sea m=8ᵇu−5 positivo, b≥3, con u recorriendo todos los enteros positivos. Durante t=3b pasos el candidato sigue el ciclo impar–impar–par. Para e entre 3 y 3b considere el vecino aₑ=m+5−2ᵉ cuando es positivo. En el centro e=b, su distancia a m crece como 2ᵇ y, **con densidad que tiende a uno**, visita al candidato antes de su primer descenso. Esto ocurre simultáneamente para todos los grupos con |e−b|≤K cuando K=o(√b). Para |e−b|/√b→∞ la probabilidad individual de visita tiende a cero. A escala crítica, si 0<ε≤|e−b|/√b≤Λ<∞, la probabilidad individual permanece separada de cero y de uno.

El resultado incluye de una vez muchos orígenes que no son potencias de dos. Para cualquier z>5 cuya magnitud Fᵗ(z) llegue a 1 en esos t pasos, llame e al número de salidas pares hasta la primera llegada. Si z<m+5, su alumno es m+5−z. **Todos los alumnos de un mismo e** están en el mismo sitio y con el mismo peso en t. Cada conclusión de visita equilibrada posterior al corte para ese e se transmite al grupo entero. En los resultados de ausencia se permiten relojes arbitrarios hasta el descenso.

## Estado exacto y coste de alejarse del centro

Sea X=9ᵇu−5 el sitio del candidato en t. Un z que ya alcanzó 1 sólo añade impares después de esa llegada. En t su contador es 3b−e y su sitio en la órbita positiva es

    Y = 3^(3b−e)u−1 = 3^(b−e)(X+5)−1.

Para la potencia de dos z=2ᵉ esto se ve eliminando primero e divisiones. Candidato y grupo llevan una diferencia de pesos de módulo |b−e|. En e=b están a cuatro unidades y con igual peso. Se permite ignorar los finitos representantes demasiado pequeños al calcular densidades. Los z posibles a b fijo son finitos, pues Fᵗ(z)=1 tiene a lo sumo 2ᵗ orígenes. Los relojes desequilibrados de todos ellos forman un conjunto de densidad cero. Si hay cita equilibrada anterior al corte también persiste hasta después de él.

Del [control de dos cuentas y del descenso](CUENCAS_Y_VECINOS.md) con H=2b se obtiene, para cada e,

    Pᵦ(visita del grupo e) ≤ 2 exp(−(e−b)²/(4b)) + exp(−9b/400).

En la unión sobre |e−b|≥K basta pagar el descenso tardío una sola vez. Sólo hay 3b+1 estados de grupo, cualquiera que sea el número de sus orígenes. La probabilidad de que alguno de esos grupos visite es ≤2(3b+1)exp(−K²/(4b))+exp(−9b/400). En particular, con densidad que tiende a uno, **ningún grupo fuera de |e−b|<√(8b ln b)** visita antes del descenso. El [control conjunto por tramos](RADIO_DE_EXPONENTES.md) elimina el factor √ln b de esta primera cota.

## Un intervalo creciente que sí visita

Sea p(h) la fracción de pares adyacentes de enteros que siguen sin fusión equilibrada tras h pasos justos. Es el cociente exacto 1−a(h)/2ʰ del laboratorio, con p(h)→0 por [Martas](../gao20260920/Martas.md) y [Tejonas](../gao20260920/Tejonas.md). Sea hᵦ=⌊b log₂(9/8)⌋. La altura del candidato garantiza todos los sitios hasta t+hᵦ antes del descenso.

La pareja central en t es (X,X+4), con pesos iguales. Si se funden todos los cuatro pares adyacentes entre sus extremos, se funde la pareja central. Como X recorre uniformemente los residuos futuros, el fallo cuesta a lo sumo 4p(h). Ahora compare dos grupos contiguos e y e+1. Si y=Yₑ₊₁, sus sitios son y y 3y+2, con exactamente un impar más en el segundo. Este es **el estado tras un paso de la pareja adyacente (2y,2y+1)**. Al variar u, y es uniforme en los residuos de cualquier módulo binario. Condicionar al primer origen par cuesta un factor dos. Así, el fallo de esa unión tras h pasos adicionales tiene probabilidad ≤2p(h+1).

La persistencia y una unión sobre 2K pares contiguos dan, para 0≤K≤b−3,

    P(al menos un grupo con |e−b|≤K sigue sin cita en t+hᵦ)
         ≤ 4p(hᵦ)+4K p(hᵦ+1) ≤ C(1+K)/√b.

La última desigualdad usa la [cota de Cigarras para el atajo](CIGARRAS_ORDEN_DE_LA_COLA.md). Esto demuestra la visita simultánea para **todo K=o(√b)** y da una cota finita mediante p aunque la constante analítica sea grande. La franja entera también visita con probabilidad condicional que tiende a uno si se exige la [quinta salida impar y primera visita absoluta en 3b+5](SALIDAS_DEL_CICLO.md), una selección de proporción separada de cero. En esa selección la visita de los grupos e=b y e=b+1 ya ocurre en 3b+5.

## La franja crítica tiene probabilidad intermedia

Fije 0<ε≤Λ. Para todos los exponentes con ε√b≤|e−b|≤Λ√b, la densidad de visita está en [c(Λ),1−c′(ε)] para b suficientemente grande, con constantes positivas. Esta afirmación es individual, uniforme en el exponente de la franja.

**Separación de uno.** Sea g=|e−b| y H=2b. Para que se produzca una fusión entre t y t+H hay que alcanzar el nivel cero desde g. Incluso usando un cambio de nivel en cada paso, la probabilidad de evitarlo es la del paseo simple desde g hasta H. Por reflexión, para un paseo S desde cero es P(−g<S_H≤g), con los extremos discretos así elegidos por simetría. Por el teorema central del límite su límite inferior es al menos 2Φ(ε/√2)−1>0. La densidad de descender después de t+H es ≤exp(−9b/400). Una fusión anterior a t persistiría en el corte, imposible con g>0. Las visitas desequilibradas tienen densidad cero a b fijo.

**Separación de cero.** Sea α=log₂(9/8). En el corte se puede escribir la pareja con nivel g como x,3ᵍx+d, poniendo en x el sitio de menor peso. Si e≤b, d=5·3ᵍ−1. Si e>b, d=3ᵍ−5. Por tanto ln(2+|d|)=O(1+g). Se toman n=⌈a[1+ln(2+|d|)]⌉ pasos como en Cigarras; n=O_Λ(√b). En n, con probabilidad que tiende a uno, el nivel k es ≤(Λ+1)√b: la variación firmada de las cuentas tiene valor absoluto esperado ≤√n. Los momentos de raíz de los dos interceptos formales ya están uniformemente acotados en toda fecha posterior a n.

Desde k>0, elija un entero m y sea s=min(k,m). En el intervalo [k−s,k+s] la probabilidad de salir por abajo es 1/2. Su tiempo físico esperado es ≤40m² siempre que log₂(2+k+m)≤m. En efecto la función de Green vale ≤2m en cada punto, hay a lo sumo 2m niveles, y para esos niveles la suma de eᵢ+2 es ≤10m+log₂(2+k+m). Para esta última cota, al sumar v₂(i) en un intervalo de largo 2m hay a lo sumo 2m/2ʲ+1 múltiplos de 2ʲ por cada j≤log₂(k+m). Por Markov, salir por abajo dentro de 160m² pasos tiene probabilidad ≥1/4, uniformemente en el intercepto y el pasado.

Elija N fijo tan grande que 160(Λ+1)²/N<α/4 y ponga m=⌈(Λ+1)√b/N⌉. Para b grande, el requisito logarítmico vale en todos los intervalos y N·160m²≤αb/3. En a lo sumo N salidas consecutivas por abajo se alcanza cero. La probabilidad de hacerlo antes de n+αb/3 es ≥4^(−N)(1−o(1)). Se para al alcanzar cero, también si ya se estaba allí en n.

Durante las O(b) fechas usadas después de n, por la cota uniforme de los momentos y una unión, con probabilidad 1−O(1/b) ambos interceptos tienen módulo ≤b⁴ en todas ellas. Al igualarse las cuentas, su diferencia da la distancia física, por lo que su logaritmo es O(ln b). Quedan al menos αb/3 pasos antes del primer descenso, incluso después de redondear. Por Cigarras el fallo desde ese regreso cuesta O((1+ln b)/√b), uniformemente en el estado de regreso con esa distancia. Para aplicar la ley futura basta condicionar al instante de regreso y a la distancia observada allí. Se puede tomar, por ejemplo, c(Λ)=4^(−N)/2 para b suficientemente grande. El valor exacto de la probabilidad crítica y su posible función límite siguen abiertos. La [ley de la posición central](POSICION_EN_EL_INTERVALO.md) reduce los perfiles de ambos signos a la distribución de una misma anchura.

[Control entero de las identidades de grupo](cotejar_exponentes.py) · [Lemas Lean](CigarrasOrdenCola.lean) · [Evidencia](evidencia_exponentes.txt). Las estimaciones de probabilidad y el paso al límite tienen prueba escrita.
