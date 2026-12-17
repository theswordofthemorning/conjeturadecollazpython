# Ratón, Leonas, Cigarras y Vicuñas · Un triángulo entre cadenas distintas

17 de diciembre de 2026 · C241, B232 y A231 · [Relevo](RELEVO_SIETE.md) · [Triángulo anterior](TRIANGULO.md) · [Lean](CruceSiete.lean) · [Control](evidencia_cruce_siete.txt)

En positivos, T divide el par por dos y envía el impar a (3x+1)/2. Se continúa tras 1. Escribimos a∼b si hay un sitio común con relojes independientes. Para t entero no negativo sean qₜ=24t+19, uₜ=9t+7, yₜ=81t+64, z=9t+8. P(t) significa uₜ∼yₜ. Por [Vecinos](VECINAS_LAZO.md) pedir P(t) para todo t equivale a Collatz.

**Cuando 128 divide z, hay dos consultas fuera de la cadena de t que juntas implican P(t).** Cada factor dos adicional da otra ruta con otros dos índices. Los tres encuentros que construyen cada ruta son incondicionales. Resolver las consultas sigue abierto.

## C241 · Tres encuentros

Sea s=ν₂(z)≥7. Para **cada** d entre 0 y s−7 poner

    v=z/2^(d+7),   m=3ᵈv,   K=64m−1,   L=384m−2.

| Primer origen | Pasos | Segundo origen | Pasos | Sitio común |
|---|---:|---|---:|---|
| uₜ | d+2 | u_K | 1 | 288m−1 |
| yₜ | d+5 | u_L | 5 | 324m−1 |
| y_K | 6 | y_L | 7 | 19683m−61 |

En efecto, Tᵈ(uₜ)=128m−1. Desde yₜ se empieza con tres mitades hasta 9z/8−1 y siguen d impares hasta 144m−1. Dos impares más en cada caso dan la última columna. Los otros cuatro caminos se verifican sustituyendo u_K=576m−2, u_L=3456m−11, y_K=5184m−17 e y_L=31104m−98. Para los dos últimos, el término independiente sigue estas listas con signo negativo,

    17 → 25 → 37 → 55 → 82 → 41 → 61
    98 → 49 → 73 → 109 → 163 → 244 → 122 → 61.

Las pendientes se multiplican por 3/2 en los pasos impares y por 1/2 en los pares. La primera lista es el inicio de la [vuelta de −17](../raton20261212/Salidas.lean). El papel de ese ciclo es determinar una palabra de paridad en positivos.

Las tres preguntas P(t), P(K), P(L) comparan las clases de los tres sitios de la tabla por parejas. Cualesquiera dos respuestas afirmativas implican la tercera. Para una clase fija x de encuentro, definir bₓ(t)=1 si exactamente un extremo pertenece a x, y cero en otro caso. Se tiene

    bₓ(t) = bₓ(K) ⊕ bₓ(L).

Es la suma módulo dos de las diferencias de tres bits. La restricción a una clase fija importa. Si los tres sitios pertenecieran a clases distintas, los tres pares fallarían a la vez.

**Ejemplo.** Para t=56 se tiene z=512, s=9. Se obtienen las rutas (255,1534), (383,2302) y (575,3454). Por la primera, 511 y 2302 llegan a 1151 en dos y un pasos, 4600 y 13813 llegan a 1295 en cinco y cinco, y 20719 y 124318 llegan a 78671 en seis y siete. Obsérvese que 2302 aparece aquí como valor de u₂₅₅ y como índice en otra ruta.

**Disjunción.** K y L son 63 y 62 módulo 64. Ninguno tiene entrada por F y ninguno tiene salida, pues K es impar y L≡1 mod 3. Ambos son mayores que t. Cada uno determina de qué lado procede y recupera m. Como 3∤z, se recupera d=ν₃(m), luego v y por fin t. Así los 2(s−6) índices están en cadenas unitarias distintas, incluso al variar t.

En particular para cualquier función f≥0 de soporte finito en los índices y el conjunto R definido en A231,

    ∑_{t con bₓ(t)=1} ∑_{d admisible} min(f(K),f(L)) ≤ ∑_{i∈R con bₓ(i)=1} f(i).

Cada sumando se cobra en el único lado separado y éste pertenece a R. Elegir el indicador de un intervalo permite contar simultáneamente todas las rutas con los dos destinos en ese intervalo. Los destinos crecen con d. La multiplicidad por sí sola no produce una ganancia uniforme en un solo bloque.

## B232 · El primer contacto fuera de la cadena

Sean t>0 múltiplo de 4 y de 3^(r+4), i,r naturales, 2ⁱ∣z. Poner f=32t/9+2 y k*=9t/2+3. Si A=uₖ o yₖ con 0≤k≤k*, Tʲ(A)=Tⁱ(uₜ) y wⱼ(A)≤i+r+2, la lista completa es

| A | j | wⱼ(A) | Condición |
|---|---:|---:|---|
| uₜ | i | i | siempre |
| u_f | i+5 | i+2 | i≥1 |
| u_{k*} | i−1 | i−2 | i≥2 |

La cadena de t consta de t,f porque t≡0 mod 4 y f≡2 mod 3. La tercera fila toca otra cadena y se alcanza porque u_{k*}=2T²(uₜ). Cuando 128∣z, k* es K para d=0.

**Prueba de exhaustividad.** Ampliar la clasificación de [B231](RELEVO_SIETE.md#b231--todos-los-contactos-hasta-f). Los nuevos topes son u_{k*}=9z/2−2 e y_{k*}=81z/2−17.

Si j<i, la forma inversa da A+M=QW con W=(3/2)^(i−j)z múltiplo de tres. Q=1 y Q=9 quedan excluidos por los restos módulo 9 de A, que deben ser 7 o 1. Para Q=3 se tiene M=2, por lo que sólo cabe el extremo izquierdo y W=3z/2. De ahí j=i−1 y el peso j−1, pues Q tiene exponente uno. Para Q=27, M≤8 da A≥81z/2−8. Para Q≥81 basta M≤Q/2. Ambos exceden el tope.

Si j=d'+i, usar la traslación ya probada en B231 con w=w_{d'}(B),

    A=B+2^d' n,  81∣n,  3ʷn=9Qt,  T^d'(B)=8Q−M,  8·2^d' n≥9t(B+1).

Por el resto y la última desigualdad, B≥43 a la izquierda o B≥388 a la derecha excederían los nuevos topes. A los seis centros anteriores se agregan sólo 34 y 307. Desde 34 se llega a 1 en diez pasos sin destino admisible. Desde 307 la única visita admisible es a 7 en el paso 15, con seis impares,

    307, 461, 692, 346, 173, 260, 130, 65, 98, 49, 74, 37, 56, 28, 14, 7.

Luego se sigue el camino de 7. Se requeriría Q=1, A=307+32768t/81>307+729t/2=y_{k*}, usando t>0. Los otros seis centros dan las dos filas antiguas. Esta prueba permite cualquier cantidad de pasos pares.

## A231 · Eliminar también el relevo

Sea R el conjunto que queda al omitir la unión de

    t≡0 mod 36,     t≡56 mod 128,     t≡3842 mod 8192.

La segunda condición equivale a 128∣z. La tercera recoge exactamente los f=F(a) con 36∣a y 256∣9a+8. En efecto a=2304v+1080 y f=8192v+3842. Para cada t omitido aplicar la primera fila pertinente de la tabla, v≥0.

| t | Destinos posibles | Razón |
|---|---|---|
| 128v+56 | 576v+255, 3456v+1534 | C241 con d=0 |
| 8192v+3842 | 15552v+7295, 93312v+43774 | Volver a a por F y usar C241 con d=1 |
| 36v restante | 128v+2 | F |

Los cuatro destinos de cruces están en R por sus restos módulo 64. El de F es 2 mod 64 y sólo podría excluirse si su preimagen hubiese caído en la primera fila. Los destinos de cruces se distinguen por la recuperación de d y t de C241, y F es inyectiva. Sustituyendo en la tabla, qₜ<qᵢ<32qₜ para cada destino i.

Así **Collatz equivale a P(t) para todo t∈R**. Para cada clase x, cada separación omitida exige una separación en un destino propio. Los enteros no negativos con qₜ en [32ⁿ,32ⁿ⁺¹) aportan Bₙ separaciones, de las cuales Dₙ tienen t∈R. Se obtiene

    Bₙ ≤ 2Dₙ+Dₙ₊₁.

Una separación conservada puede contar por sí misma y por una única omitida. En el bloque siguiente sólo sirve el segundo papel. Por tanto sigue bastando la [regla de 23](COLA_LAZOS.md#objetivo-por-bloques-de-razón-32) en R. La familia de [A229](VISITA_SIETE.md) pierde a la vez su origen y el relevo. La [salida de la racha](SALIDA_CRUCE.md) examina lo que sucede en K.

## Alcance y reproducción

[CruceSiete.lean](CruceSiete.lean) certifica C241 para todo d admisible, la disjunción, el aislamiento de las cadenas, la asignación inyectiva de A231, la equivalencia y la cota de bloques con listas sin duplicados en el origen. B232, la suma con pesos y la aplicación asintótica tienen prueba escrita. El [control independiente](control_cruce_siete.py) usa las órbitas enteras y el árbol inverso con peso limitado. [Axiomas y compilación](evidencia_lean_cruce.txt).

    python3 -B control_cruce_siete.py --maximo 1000000 --radio 256 --cifras 5 --longitud 12
