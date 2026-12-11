# Vicuñas. Un enlace de tamaño controlado con la progresión 3 mod 24

Sea T el atajo positivo y A={3,27,51,…}. Para **cada** entero positivo x coprimo con tres, la órbita de un m∈A con m≤4096x+2275 alcanza alguno de los seis sitios x,T(x),…,T⁵(x). El camino de m hasta ese sitio usa exactamente dos salidas impares seguidas de divisiones. En este sentido preciso, cinco pasos dan la mejor pendiente posible para cualquier horizonte fijo.

## Prueba por clases

Para una unidad y módulo 27 sea e(y) el único exponente entre 1 y 18 con 2ᵉy≡8 mod 27. El origen A(y)=(2^(e+2)y−5)/9 es el menor de la progresión que llega a y por las palabras prescritas. Es el caso K=2 de la [fórmula de enlace](UNA_PROGRESION_SUFICIENTE.md). Cada Tʲ(x) sigue siendo una unidad módulo tres.

Fije un horizonte h. Los primeros h bits de x y su resto módulo 27 fijan las paridades y cada exponente e(Tʲx) para 0≤j≤h. Por tanto cada candidato A(Tʲx) es afín en x en esa progresión. Su pendiente, si han ocurrido r impares, es 2^(e+2)3ʳ/(9·2ʲ). Entre los h+1 candidatos escoja el de menor pendiente y, a igualdad, menor aditivo. Con h=5 hay 576 clases de unidades módulo 864. El cotejo racional comprueba en cada clase que la pendiente elegida es ≤4096 y que en su primer representante x el valor es ≤4096x+2275. Ambas desigualdades dan la cota en toda la clase, incluidos los representantes pequeños.

Un cálculo independiente usa sólo los 18 restos ternarios. Sea c₀(a)=2^(e(a)+2)/9. La peor pendiente que se obtiene eligiendo el mejor de los primeros h+1 sitios cumple

    cₕ₊₁(a) = min(c₀(a), max(cₕ(a/2)/2, 3cₕ((3a+1)/2)/2)).

Aquí 1/2 es la unidad 14 módulo 27 en los argumentos. Ambos primeros pasos son posibles en cada resto y se puede imponer cualquier continuación finita de paridades. Para verlo, una palabra de longitud h determina un resto módulo 2ʰ y el teorema chino del resto lo combina con a mod 27. Para h=0,1,2,3,4 los máximos son sucesivamente 2²⁰/9, 2¹⁹/9, 2¹⁸/9, 2¹⁷/9 y 2¹⁶/9. Para h=5 el máximo es 4096.

Para cualquier horizonte fijo h≥2, tome x≡5 mod 27 y x≡−1 mod 2ʰ. Hay enteros positivos arbitrariamente grandes en esta clase. Sus primeras h salidas son impares. Los restos ternarios de los sitios son 5, 8, −1, −1,… y los exponentes de enlace son 16, 18, 12, 12,… . En el sitio dos la fuente vale exactamente 4096x+2275. Las fuentes anteriores son mayores y las siguientes crecen con el sitio. Esto también certifica el mejor aditivo para la pendiente 4096 con cualquier horizonte fijo h≥5. La optimalidad concierne sólo a los enlaces con dos impares seguidos de divisiones.

## Una pregunta sobre cada miembro de una sola familia

Al admitir hasta cinco impares adicionales en el enlace, [la caída suficiente baja a un factor 90](VISITA_DESDE_UNA_PROGRESION.md).

Collatz equivale a que **cada m∈A con m≥8192 alcance algún x≤m/8192**. En la ida se puede tomar x=1. En la vuelta, si hubiera un miembro que no llega a 1, tome el menor de A con esa propiedad. Los 342 miembros de A menores que 8192 llegan a 1 por cálculo directo. Para el menor restante, x aparece después de salir de m y es coprimo con tres. La cota produce otro miembro m′ de A cuya órbita se encuentra con la suya y que verifica

    m′ ≤ 4096x+2275 < 8192x ≤ m.

Por minimalidad, m′ llega a 1 y desde el sitio común también lo hace m. Esto prueba la convergencia de A bajo la hipótesis. Todo positivo o bien es coprimo con tres o bien alcanza una unidad en su primera salida impar. El enlace con A extiende entonces la conclusión a todos. El factor 8192 se eligió para absorber el aditivo incluso en x=1. La visita o caída requerida en **cada** miembro grande sigue pendiente. También se puede mantener la [partición universal en dos restos pendientes](COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos) y buscar un encuentro con cualquier menor.

La cota usa un recuento entero exacto de clases con extensión afín demostrada. La equivalencia final tiene prueba escrita e incluye la base finita verificada. [Cotejo por dos métodos](cotejar_enlace_a_cinco_pasos.py) y [salida reproducible](evidencia_enlace_a_cinco_pasos.txt).
