# Pingüinas. La frontera de carga de Frinkle y Nikzad

*Siempre más al sur.*

El borrador de Karl Frinkle y Behzad Nikzad del 8 de diciembre pregunta si la carga λ=E−2O alcanza cada entero negativo. En su §6.3 lo hacen equivalente a que ℓₖ=min{λ(n): n llega a 1, O(n)≤k} tienda a −∞ y a que termine cada meseta no positiva. La respuesta a los tres enunciados es afirmativa **si se aplica la ley gaussiana de David Leen**. La deducción usa identidades elementales. Las pruebas analíticas de los preprints se citan como insumos externos. [Frinkle y Nikzad, §§6.1–6.3](https://hexagonmath.org/pdf/2612.00891v1). [Leen, teorema 1.1](https://doi.org/10.5281/zenodo.23046896).

## De la primera llegada a la carga

Sea B el conjunto de enteros positivos que llegan a 1. Para n∈B se cuentan, hasta su primera llegada, las E divisiones ordinarias y las O operaciones impares 3x+1. Cada operación impar va seguida de una división. En el mapa abreviado E es por tanto el número total de pasos. En 1 ambos recuentos son cero. Por ejemplo, 27 tiene E=70 y O=41, luego λ=−12. Doblar una semilla añade una división inicial y conserva O, de modo que 2ʲ·27 tiene carga −12+j.

Con logaritmos naturales, d=log(4/3), μ=2/d, σ²=2(log 3)²/d³ y ρ el producto de 1+1/(3x) sobre los impares antes de 1, resulta

    2ᴱ = n·3ᴼ·ρ,       λ log 3 = 2 log ρ − d(E−μ log n).

Las entradas impares son distintas y, ordenadas, la i-ésima es al menos i. Esto da 1≤ρ≤∏(1+1/i)=O+1≤E+1. Sirve para cualquier paridad inicial. Este empaquetamiento está ya en el trabajo de Leen. El resultado estadístico de ese autor, en densidad natural absoluta sobre los enteros, es dens{n∈B, n>1: (E−μ log n)/(σ√log n)≤t}=hΦ(t), con h=dens B>0 y Φ la distribución normal estándar. Por compacidad en probabilidad del reloj normalizado, la parte de B con E>2μ log n tiene densidad cero: para cada K fijo, a partir de cierto n esa parte exige reloj normalizado >K, y luego se hace K→∞. En el complemento log ρ≤log(2μ log n+1)=o(√log n). Como (dσ/log 3)²=μ, la simetría y continuidad de Φ, acotando el error por ±ε, dan

    dens{n∈B, n>1: λ(n)/√(μ log n)≤t} = h Φ(t)    para todo t real.

A cada lado de cualquier entero fijo q se obtiene densidad h/2 por el mismo encaje y q/√(μ log n)→0. La clase exacta q tiene densidad cero y las cargas son ilimitadas hacia abajo. Para realizar q basta tomar λ(n)≤q y doblar n exactamente q−λ(n) veces. Para todo k≥O(n) la frontera ya es ≤λ(n), y por monotonía tiende a −∞. Por el teorema 6.5 de los autores, para cada q≤0 existe también un u impar de carga q con u≡2 mod 3.

## Cuántas veces aparece exactamente q

Escribamos A_q(Y)=#{n≤Y: n∈B, λ(n)=q}. Para cada ε>0 existe c>0 tal que, para todo Y suficientemente grande,

    c·Y exp(−ε√log Y) ≤ A_q(Y) = o(Y).

En particular log A_q(Y)/log Y→1. Para la demostración se escoge b>0 tan pequeño que b log 2<ε. La banda −b√log n≤λ(n)≤−(b/2)√log n tiene densidad positiva δ por la fórmula anterior. Por diferencia de los conteos hasta X y 2X, hay al menos δX/2 de sus miembros en [X,2X) para todo X suficientemente grande. Allí λ(n)≤q y la aplicación n↦2^(q−λ(n))n es inyectiva: dos enteros distintos del intervalo semiabierto no comparten su parte impar. Las imágenes quedan por debajo de 2X·2^q exp(b log 2·√log(2X)). Basta tomar X=Y exp(−ε√log Y)/2. El límite superior o(Y) ya sigue de la ley. No se obtiene un equivalente del tipo Y/√log Y.

También hay una deducción independiente del cambio de variables gaussiano a partir del teorema A de Leen sobre tiempos extremos. Tome c=15/2>μ. Hay semillas terminantes arbitrariamente grandes con E≥c log n. En ellas λ log 3≤−(d−2/c)E+2log(E+1)→−∞. La simple operación de doblar concluye. Este segundo preprint usa resultados del primero en su propia prueba. [Leen, teorema A](https://doi.org/10.5281/zenodo.23268829).

## Un rayo inverso desde una raíz especificada

Hay otra implicación, ahora del teorema 5 y el teorema 6 de Lyapunov Weaver. Desde una unidad impar positiva y>1 que llega a 1, se usa Iₑ(x)=(2ᵉx−1)/3 cuando es entero coprimo con 3, 1≤e≤6. El hijo es impar y su primer paso entre impares vuelve a x. En cada raíz hay dos etiquetas legales. Tomamos v(s) en las 18 unidades módulo 27, en orden creciente, con numeradores

    0, −160, 159, 28, 320, −1, −132, −33, −238,
    160, 188, −320, 127, −292, −160, 287, 447, −398

y denominador 160. Para cada unidad x mod 81 se da probabilidad 999/1000 a la etiqueta de menor e+v(Iₑ(x) mod 27) y 1/1000 a la otra (empate por e creciente). Sea K la transición sobre celdas bajo la ley estacionaria del teorema 5. Condicionada a s, las tres extensiones s+27t, t=0,1,2, pesan 1/3. Promediando e+v(hijo) sobre etiquetas y extensiones y restando v(s), el mínimo y máximo exactos son 477839/240000 y 479603/240000. Bajo la ley estacionaria se cancela Kv−v. El teorema 6 transfiere el gasto medio A a los exponentes reales desde y, casi seguramente para esta regla, con A≤479603/240000<2. La cota finita se reproduce en dieciocho filas. Weaver aporta la transferencia al entero especificado, además de una política publicada más fuerte en 162 celdas. [Weaver, teoremas 5–6 y corolario 8](https://rstation.ai/problems/collatz/papers/127/v1).

A profundidad t la trayectoria tiene O(y)+t impares y carga λ(y)+Σeᵢ−2t. Por tanto existe un rayo con límite de carga por impar A−2≤−397/240000. Tomando y=5 se obtiene limsup ℓₖ/k≤−397/240000. La política publicada de Weaver da incluso limsup ℓₖ/k≤−31/500 usando A<969/500. Estos números controlan la frontera para todo k suficientemente grande en el sentido del límite superior. El plazo a partir del cual se observa una pendiente concreta no queda calculado.

## Por qué la carga sola no descarta la entrada 250817

Fijemos cualquier z de [B₀/2,B₀) coprimo con 3, B₀=393216. Sea Z=3·2⁹⁵. Un conjunto finito reúne todos los estados hasta la primera llegada a 1 de los inicios terminantes <Z. Sea H su máximo. Existen j arbitrariamente grandes con y=(2ʲz−1)/3 entero impar y coprimo con 3: entre los exponentes de la paridad correcta, 2ʲz recorre 1,4,7 módulo 9, y dos residuos sirven. Elija y>max(H,Z,100). La primera entrada desde y bajo B₀ es z, porque el último valor antes es 2z≥B₀ y los demás, salvo y, son divisiones descendentes. Todo ancestro de y que llegase a un entero <Z antes de y daría una trayectoria terminante desde ese entero que pasa por y, contradiciendo la definición de H. Esto incluye estados pares intermedios.

Aplicamos el rayo anterior desde y. En sus prefijos en sentido directo, desde el ancestro hasta y, todas las entradas son ≥Z y distintas. El [certificado de mínimos](PANDAS_ENTRADAS.md) en K=95 da log ρ_alto<1/32. El enlace de y a z añade sólo 1+1/(3y). La base da ρ(z)≤p=2⁶¹/(993·3³²). El producto total hasta 1 está acotado por exp(1/32)(1+1/300)p<4/3. Simultáneamente la carga del prefijo hasta z tiende a −∞ porque el enlace añade la constante j−2. Así hay cargas arbitrariamente negativas en trayectorias que entran por cualquiera de esos z y mantienen residuo <4/3. Esto incluye z=250817. Es una existencia condicionada a la transferencia de Weaver. El máximo H no se calculó. La pregunta local que queda es cómo controlar la suma ponderada de defectos inversos a lo largo de todos los prefijos.

El [verificador](verificar_frontera.py) reproduce el certificado y obtiene independientemente un entero concreto de 9120 bits con E=47856, O=24440 y λ=−1024, cotejando su primera llegada ordinaria. Sus doblados realizan todos los enteros ≥−1024 sin insumos analíticos. Los [lemas Lean 4.32.2](CargaFrontera.lean) tratan primeras llegadas, doblados, identidad, escala de varianza y deriva. El límite gaussiano, el teorema ergódico externo y el conteo asintótico tienen el alcance indicado arriba.

La [aproximación a carga prescrita](PANDAS_CARGA_Y_RESIDUO.md) refuerza este caso: para cada carga exacta el cierre del conjunto de residuos en unidades es el mismo, y contiene una cantidad no numerable de puntos.

## Dos pasos impares permiten prescribir el resto de la semilla

**Lema aritmético.** Sean x>1 una unidad impar terminante de carga p y q′ un entero deseado. Fijemos m≥0 y u módulo 3ᵐ. Si s=q′−p+4>2·3^(m+1), hay un inicio impar v≡u mod 3ᵐ que alcanza x al cabo de exactamente dos operaciones impares y s divisiones. Sea f el menor entero positivo con

    2ᶠ ≡ 2ˢx−3−9u   (mod 3^(m+2)).

El lado derecho es unidad y 2 genera el grupo de unidades módulo toda potencia de 3. En efecto, v₃(4^(3^j)−1)=j+1 por inducción, cubando 1+3^(j+1)t con 3∤t. Junto con 2≡−1 mod 3 esto da orden 2·3^(m+1) módulo 3^(m+2). Así f<s y e=s−f≥1. Defina w=(2ᵉx−1)/3 y v=(2ᶠw−1)/3. La congruencia módulo 3 hace entero a w. La igualdad 9v=2ˢx−2ᶠ−3 da v entero y v≡u módulo 3ᵐ. Tanto v como w son impares y 3∤w. Para x grande son >1; de hecho x≥5 implica w≥3 y v>1 salvo que w=2 o 1, imposibles aquí (si v=1 tendríamos 2ᶠw=4). Los siguientes dos estados impares desde v son exactamente w y x. Se obtiene λ(v)=p+s−4=q′. A título ilustrativo, la condición u≡2 mod 3 produce directamente un miembro impar de la clase elegible de Frinkle y Nikzad. El código proporciona uno de carga −1000.

Se puede fijar además un residuo binario r módulo 2ᵇ. Ponga 0≤r<2ᵇ, t=Tᵇ(r), y sea o el número de pasos impares de esa palabra de b pasos; para el residuo cero se permite T(0)=0 sólo para calcular la palabra. Todos los r+2ᵇj tienen esa palabra e imagen t+3ᵒj. Para imponer n≡r₃ mod 3ᵃ, elija j₀≡(r₃−r)2⁻ᵇ mod 3ᵃ. Aplique el lema con m=a+o, u=t+3ᵒj₀, q′=q−b+2o. El resultado v recupera n=r+2ᵇ(v−t)/3ᵒ. Para x suficientemente grande, los estados de este prefijo son positivos y mayores que 1 porque son funciones afines crecientes de j. El nuevo inicio tiene carga q y ambos restos prescritos. Fijados b,a,r,r₃,q, su tamaño satisface n≤C·2^(−p)x para x grande. Diferentes x dan diferentes n: después de b pasos abreviados y dos pasos entre impares se recupera x.

**Consecuencias.** Si las cargas son ilimitadas hacia abajo, cada q ocurre infinitas veces en cada clase módulo 2ᵇ3ᵃ. Para conseguir unidades impares x de carga muy negativa desde cualquier testigo, quite sus t potencias de 2 iniciales y, desde el impar v>1, pase a x=(3v+1)/2ʰ con h=v₂(3v+1). Entonces x es una unidad impar y λ(x)=λ(n)−t−h+2≤λ(n)+1. Se pueden escoger x arbitrariamente grandes. Esto demuestra en particular que cada conjunto elegible U_q de §6.3 es infinito bajo cualquiera de los insumos de existencia anteriores.

Bajo la ley gaussiana se conserva incluso el orden de conteo inferior al prescribir ambos restos. Para cada ε>0 elija β>0 con β log 2<ε. Tome en [X,2X) la banda −3β√log n/4≤λ(n)≤−5β√log n/8. Da δX+o(X) semillas con δ>0. Descarte t≥J o h≥J. La primera excepción tiene densidad 2⁻ᴶ. Para t<J, la segunda ocupa para cada t exactamente una clase módulo 2^(t+J), pues 3 es invertible módulo 2ᴶ y el representante es impar para J≥1. La suma de densidades de estas excepciones es menor que 3·2⁻ᴶ. Elija J fijo con este total <δ/2. Cada x obtenido de los restantes se encuentra entre dos múltiplos positivos de X y tiene a lo sumo J² preimágenes (fijar t,h determina n). Por tanto quedan ≫X unidades impares distintas tales que −β√log X≤p≤−(β/2)√log X para X grande. Las dos operaciones y el prefijo dan ≫X imágenes distintas de carga q y en la clase prescrita, todas ≤CX exp(β log 2·√log X). Tomando X=Y exp(−ε√log Y)/2, caben bajo Y. El límite superior o(Y) sigue de la clase de carga completa. En particular el mismo conteo inferior se aplica a U_q, cuyos miembros son los enteros de carga q congruentes con 5 módulo 6.

En la [aproximación de residuos](PANDAS_CARGA_Y_RESIDUO.md) también se pueden prescribir esos restos: elija un x muy profundo en el rayo inverso desde y y añada estas dos operaciones y el prefijo. Todos sus estados antes de y siguen por encima del corte R por la elección de y. El nuevo n aún pasa por z y su residuo vuelve a acercarse a ρ(z). Para obtener un n unidad se elige r₃ coprimo con 3 cuando a≥1. Se verificaron 108 primeras llegadas ordinarias en las 36 clases módulo 36 para tres cargas.
