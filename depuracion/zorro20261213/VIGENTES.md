# Gatas, Leonas y Perdices · Fusiones antes de bajar

[Reinicios](REINICIOS.md) · [Piezas en Lean](Vigentes.lean) · [Búsqueda](buscar_vigentes.py) · [Primeras fechas](evidencia_buscar_vigentes.txt) · [Control](control_vigentes.py) · [Resultados](evidencia_vigentes.txt) · [SQLite](VARIACIONES.md)

**Hay clases completas de parejas consecutivas cuya primera fusión simultánea tarda tanto como se quiera, sin dos entradas pares simultáneas ni descenso del impar inicial.** En la construcción de abajo, hasta la fusión ninguno de los dos sitios llega a 2¹⁸ veces el origen menor. Cambiar el orden de unas mismas piezas puede impedir que se cumplan juntos los controles de pendiente inferior y superior.

La [comparación con cajas mínimas](CAJAS.md) y [los empalmes](EMPALMES.md) permiten exigir además que no haya retornos equilibrados intermedios.

## Qué se mantiene al alargar

T divide al par por dos y envía al impar a (3x+1)/2. Se continúa después de 1. Desde (n,n+1) positivos medimos i pasos comunes. Cada lado tiene su propio peso pᵢ, número de entradas impares de tiempo 0 a i−1, y pendiente Sᵢ=3^pᵢ/2ⁱ. Se prohíbe 00, dos entradas pares en un mismo paso. Un retorno exige pesos iguales y distancia uno. Una fusión equilibrada exige pesos iguales e igualdad de sitios. La búsqueda se detiene en el primero de esos dos sucesos. La composición posterior permite varios retornos antes de la primera igualdad.

Fijar n módulo 2ʰ fija las dos palabras hasta h. En tiempo i≤h, añadir 2ʰt al origen añade 2^(h−i)3^pᵢt al sitio. Para que **toda la clase** conserve el miembro de origen impar por encima o a la altura de su inicio basta y hace falta Sᵢ≥1 en ese lado para cada prefijo. Los términos aditivos son no negativos y, si la pendiente es menor, la comparación falla para t grande. Esto controla el descenso propio. El encuentro con un menor a relojes distintos sigue siendo posible.

## Cuáles son las piezas disponibles

Los [reinicios anteriores](REINICIOS.md) de 51 y 58 pasos bajan del origen izquierdo en los pasos 40 y 39. En ambos casos la pendiente de ese prefijo es menor que uno y el representante mínimo ya baja. Los prefijos anteriores tienen pendiente mayor que uno. Con la exigencia nueva el **primer retorno** tarda 52 pasos y la **primera fusión sin retorno previo** tarda 63. Hay una clase en cada una de esas primeras fechas y una más de retorno a 53.

Si n=2a, tras un paso queda (a,3a+2). Desde ahí 11 conserva esa forma y 00 está prohibido. Para n≡1 mod 4 la pendiente impar a dos pasos es 3/4. Queda n≡3 mod 4. En dos pasos desde el representante 3 se llega a (8,1) con pesos (2,0).

[La enumeración](buscar_vigentes.py) abre un bit cada vez en los dos sitios físicos y exige la pendiente en cada prefijo. Conserva el estado de [Leonas](REINICIOS.md), con k igual a la diferencia absoluta de pesos y c igual al sitio de mayor peso menos 3ᵏ veces el de menor peso, o la distancia absoluta si k=0. En tiempo i se requiere i+k≤63. Desde los destinos (0,1) y (0,0) se invierten las mismas ecuaciones, excluyendo retornos interiores y los estados imposibles de [Cabras](../../cabras.lean) con k>0 y 3∣c. En (0,0) sólo se cuenta una vez el padre (1,1). Cada sufijo que coincide en el corte se vuelve a recorrer físicamente abriendo bits. Los cortes en 33 y 35 pasos, con 256983 y 560584 prefijos respectivamente, dan las mismas listas hasta 63. La minimalidad es un conteo exacto finito.

Para n=r+2ʰt, t≥0, el sitio menor de salida es z+3ˢt. El signo indica el orden de los dos sitios finales respecto del inicial. Las tres últimas columnas dan cotas para todos los prefijos de longitud positiva.

| Pieza | h | s | r | z | Signo | Mín. izquierdo ≥ | Mín. derecho ≥ | Máx. ambos ≤ |
|---|---:|---:|---:|---:|---|---:|---:|---:|
| G | 2 | 1 | 1 | 1 | + | 1/2 | 1/2 | 2 |
| A | 51 | 35 | 1513982993104891 | 33638384699339848 | − | 1/4 | 1/4 | 6000 |
| B | 52 | 35 | 3809329748639739 | 42318738095132995 | − | 9/8 | 1/4 | 3200 |
| E | 53 | 37 | 5082385058103291 | 254076337214392345 | − | 9/8 | 1/4 | 13500 |
| Z | 58 | 39 | 264810192172307783 | 3723264435858656327 | = | 3/32 | 3/32 | 7600 |
| Fusión directa | 63 | 45 | 3181708348915449851 | 1019124173478007183607 | = | 9/8 | 1/4 | 260000 |

[Lean](Vigentes.lean) verifica para todo t las salidas, los pesos, la ausencia de 00 e igualdad previa, y las bandas de pendientes en unidades de 1/32. El [control físico](control_vigentes.py) comprueba además que ningún prefijo propio de estas piezas es retorno. Basta t=0 para eso porque a igual peso los dos sitios se trasladan por igual. Composición, altura absoluta y duración se prueban aquí por escrito.

## Colocar los retornos de Gatas

Al terminar una pieza con sitios consecutivos se los ordena de menor a mayor, sin perder la identidad de los lados originales. La pendiente acumulada S es común en ese instante. El coeficiente de t en el menor es impar, por lo que imponer la siguiente pieza de longitud l determina exactamente un resto de t módulo 2ˡ. Al levantar de nuevo se multiplican los factores 3ˢ. Cada receta determina una clase completa. Las recetas distintas de igual plazo son disjuntas porque se recuperan cortando en los primeros retornos.

Tomar cualquier palabra de K letras A o B. Empezar por E. Después de E y de **cada letra** añadir G hasta que S quede por primera vez por debajo de 16. Acabar con Z. Cada G multiplica por 3/4, por lo que antes de cada letra y de Z se cumple 12≤S<16. E requiere cuatro G. Para A hacen falta diez u once y para B ocho o nueve, por comparación de los extremos 12 y 16 tras multiplicar por 3³⁵/2ʰ.

Si hay a letras A, b letras B y g piezas G, el plazo H y el peso final de cada lado son

    H = 111 + 51a + 52b + 2g ≤ 119 + 73K,
    s = 76 + 35K + g.

El g total está determinado por a,b. Justo antes de Z el producto de todos los factores debe estar en [12,16), intervalo de razón 4/3 con sólo un extremo incluido. Por tanto hay al menos binomial(K,a) clases de los mismos H y s.

La pendiente del lado inicialmente impar es al menos 9/8 en cada prefijo positivo. Dentro de E se usa la tabla, dentro de A y B basta 12/4, cada G empieza en 16 o más y Z da 12·3/32. En ambos lados Sᵢ≥1/4 y Sᵢ≤2¹⁷, pues 16·7600<2¹⁷ y todo G empieza con pendiente menor que 16·23. Así **Tⁱ(n)≥9n/8** para 1≤i≤H y la primera igualdad tiene lugar en H.

## El control con las mismas piezas

Conservar E, la palabra, los g ejemplares de G y Z. Colocar ahora j de los G antes de la palabra y el resto después, para 0≤j≤g. F exige Sᵢ≥1 en el lado inicialmente impar y C exige Sᵢ≤2¹⁷ en ambos. Para K≥2 **ninguna** de estas colocaciones logra F y C juntas. En efecto, E invierte el par y G conserva el orden. El lado de origen impar entra por la derecha en la primera letra. En sus dos primeros pasos la pendiente local llega a 1/4, así que F requiere entrar con al menos 4. Al salir ya se supera 4·11. En cualquiera de las dos letras posibles la cima local supera 3100 por [cálculo racional](evidencia_vigentes.txt). Por ello la segunda sobrepasa 4·11·3100>2¹⁷.

Con a=⌊K/2⌋ se cuentan uniformemente las recetas dentro de cada serie. Los dos ensayos comparten longitudes y pesos. En K=1 la colocación repartida también figura entre las agrupadas.

| K | H | s | Agrupadas | F | C | F y C | Repartidas, todas con F y C |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 189 | 124 | 14 | 9 | 13 | 8 | 1 |
| 2 | 262 | 170 | 50 | 18 | 26 | 0 | 2 |
| 3 | 330 | 213 | 99 | 27 | 39 | 0 | 3 |
| 4 | 403 | 259 | 264 | 54 | 78 | 0 | 6 |

## De las pendientes a la altura real

Para cada origen u=n,n+1, con S₀=1, la identidad telescópica da

    Tⁱ(u)/Sᵢ = u + Σ_{0≤j<i, Tʲ(u) impar} 1/(3Sⱼ) ≤ n+1+4H/3.

En los K comienzos de letra los mínimos de las parejas son distintos. Si se repitiese una pareja sin orden, la igualdad final habría ocurrido antes por determinismo. Cada mínimo es menor que 16(n+1+4H/3) y pertenece a uno de dos residuos módulo 2⁵¹. Luego

    K ≤ 2 + 32(n+1+4H/3)/2⁵¹.

Sustituyendo H≤119+73K y n≥5082385058103291>2⁵² se obtiene K<n/2⁴⁰ y H<n/2³². En particular cada comienzo tiene mínimo menor que 32n y **todos los sitios son menores que 2¹⁸n**, incluido el caso t=0.

Tampoco puede continuar la receta repartida infinitamente sin Z. Con comienzos distintos el argumento anterior acota todo prefijo. Si se repite una pareja, el segmento entre las dos fechas multiplica la suma de los sitios por una pendiente común y añade un término estrictamente positivo. Al repetirse la suma, esa pendiente es menor que uno. Las sucesivas repeticiones forzadas por la pareja harían tender a cero las pendientes acumuladas, en contradicción con la cota inferior.

## Cuánto puede durar desde un n dado

Se aplica la idea de [palabras de Perdices](../perdices20261007/COMPLEJIDAD.md) a las letras antes de sus G. Sean b₀=⌈log₂(32n)⌉, d=⌈b₀/68⌉ y p(d) el número de subpalabras distintas de d letras. Cada subpalabra admite a lo sumo d+1 repartos de G. En efecto, la fase inicial θ=log en base 4/3 de S/12 pertenece a [0,1). Poniendo λᵢ=log en base 4/3 de (3³⁵/2^hᵢ), con hᵢ=51 o 52, el total de G hasta la letra j es

    ⌊θ + λ₁ + … + λⱼ⌋.

Cada j aporta a lo sumo un punto de corte. Las d letras con sus G fijan al menos 68d bits y determinan el mínimo de comienzo, pues es menor que 2^b₀. Contar los comienzos distintos da

    K ≤ d−1 + (d+1)p(d).

Si K<d la cota es inmediata. En particular, para una sola letra repetida K≤2d. Con período acotado el plazo es O(log n).

También hay una cota uniforme para palabras arbitrarias. Asignar costes l_A=145/2 y l_B=137/2. El [control con potencias enteras](control_vigentes.py) comprueba hᵢ+2λᵢ>lᵢ. Una palabra de coste L fija más de L−2 bits por la fórmula de la parte entera. Desde cada comienzo parar al alcanzar coste b₀+2. Faltan a lo sumo D−1 comienzos demasiado próximos al final, con D=⌈2(b₀+2)/137⌉.

Las palabras de parada tienen coste menor que b₀+75 y ninguna es prefijo propio de otra. Asignar pesos auxiliares 49/100 y 51/100 a A y B y multiplicarlos para obtener w. Son sólo pesos de conteo. Para cada letra se comprueba wᵢ·2^(lᵢ/70)>257/256 elevando a 140. Una palabra de parada de j letras admite como máximo

    j+1 ≤ 256(257/256)^j ≤ 256w·2^((b₀+75)/70)

posibles repartos y cada uno identifica un solo comienzo. La suma de w es como máximo uno por disjunción de prefijos. Resulta

    K ≤ D−1 + 256·2^((b₀+75)/70),     H = O(n^(1/70)).

Todo esto vale para la receta repartida. No se ha acotado la duración hasta el primer descenso de una órbita arbitraria. Queda buscar si el límite de potencia puede reducirse usando las congruencias entre comienzos consecutivos.

## Reproducir

Usar las dependencias de [Reinicios](REINICIOS.md) y su módulo compilado en LEAN_PATH.

    lean Vigentes.lean
    python3 -B buscar_vigentes.py --cortes 33 35 --hasta 63
    python3 -B control_vigentes.py --hasta 4
