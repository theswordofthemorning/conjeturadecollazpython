# Camaleonas · Dos tramos separados de la primera mitad

[El corte](PERFILES_CAMALEONAS.md) · [La diferencia modular](FILTRO_CAMALEONAS.md) · [Control independiente](control_empalme_camaleonas.py) · [Resultados](evidencia_empalme_camaleonas.txt)

**La primera mitad permite reconstruir la segunda a partir de las posiciones de sus últimos E impares**, si la palabra tiene el perfil y el origen pequeño que exigiría un contraejemplo. Para comprobar el enlace se usan potencias de tres. Además, cuando el valor en el corte está acotado y la escala es suficientemente grande, al comienzo de la primera mitad queda otro tramo que determina el origen entero. Las dos lecturas dejan un hueco que crece con la escala.

Todo se refiere al atajo T en enteros positivos, con T(x)=x/2 para x par y T(x)=(3x+1)/2 para x impar, sin detenerse en 1. Se cuentan entradas desde cero, una por paso. Usamos los [perfiles y sus tres filas](PERFILES_CAMALEONAS.md#qué-palabras-entran). Sean k≥2, j=uk y h=⌊j/2⌋. La palabra U recoge las primeras h entradas. En esta nota V contiene **todas** las j−h entradas restantes, incluida la última si j es impar. Los criterios son deterministas.

## La lectura hacia atrás

Sea W una palabra de n pasos con p impares, desde x hasta z=T^n(x). Escribimos B(W) para su [término afín](TransporteRacional.lean). Si E≤p,

    2^n z = 3^p x + B(W),
    2^n z ≡ B(W)   módulo 3^E.

El coeficiente 2^n es invertible módulo 3^E. La segunda línea determina z exactamente cuando se sabe de antemano que 0≤z<3^E. Más explícitamente, sean ℓ₁,…,ℓ_E las distancias al final de W de los últimos E impares, empezando por el más próximo y contando su propia entrada. Entonces

    z ≡ Σ_{i=1}^E 3^(i−1) · 2^(−ℓᵢ)   módulo 3^E.

Se usa el inverso modular para los exponentes negativos. En B(W) cada impar anterior a ésos lleva un factor 3^E. La fórmula por distancias se obtiene por escrito de la identidad afín. [Lean demuestra la unicidad por divisibilidad](SufijoTernario.lean) y el [control](control_empalme_camaleonas.py) compara la suma por distancias, B y la iteración directa.

Por ejemplo, con h=5 y L=2, dos entradas iguales r=s=1 tienen diferencia cero y ambas son menores que 2^L. El [filtro por diferencia](FILTRO_CAMALEONAS.md) las acepta. La primera palabra es 10101. Sus dos últimos impares están a distancias 1 y 3. La suma 2^(−1)+3·2^(−3) vale 2 módulo 9. La salida real es 2, por lo que s=1 falla. Es un ejemplo del enlace general a pequeña escala, fuera de la tabla de perfiles.

## Qué tramo basta en cada fila

| u | q | d | w | L | t | E |
|---:|---:|---:|---:|---:|---:|---:|
| 654 | 412 | 85 | 34 | 32k | 93k | 26k |
| 569 | 378 | 120 | 48 | 61k | 81k | 39k |
| 449 | 330 | 200 | 80 | 112k | 46k | 71k |

En U se pueden omitir las t primeras entradas y usar W=U[t,h). Para toda palabra con perfil, el peso de U es al menos qk−(j−h) y el de sus primeras t entradas es estrictamente menor que qt/u. Al restar quedan al menos E impares. La tabla cumple 3^E>2^L y 3^E>2^80.

Si el perfil corresponde a una órbita de origen y que cumple

    3^(wk) y ≤ 2^(dk+⌊4k/5⌋),                                       (1)

entonces [ambas entradas](CajaMitades.lean) y e Y=T^h(y) son menores que 2^L. Basta calcular el residuo de la suma por distancias en [0,3^E). Si no está en [1,2^L), se descarta la palabra. Si está dentro, sólo hay una V posible, la de los j−h pasos desde ese residuo.

### Probar dos trozos generados por separado

Se puede empezar con una unidad r módulo 3 que satisface (1) y un entero 0≤s<2^L, sin suponer que T^h(r)=s. Se generan U desde r y V desde s. Se comprueban las condiciones de peso, franja y sufijos del perfil en la concatenación UV, sin pedir que ya proceda de r. Bajo esas hipótesis,

    T^h(r)=s    ↔    3^E divide a 2^(h−t) s − B(U[t,h)).

Hay que justificar que la salida real de r cabe en el módulo **antes** de usar el enlace. Por levantamiento de paridad existe una unidad y que realiza UV. Su perfil da la cota de peso en la primera mitad, compartida por r. Si r no llega a 1 hasta h+80, [la estimación por peso](CajaMitades.lean) da T^h(r)<2^L. Si llega antes de h o en h, la salida es 1 o 2. Si llega entre h y h+80, la salida es a lo sumo 2^80 porque ningún paso divide por más de dos. En los tres casos la salida es menor que 3^E. La [prueba del sufijo](SufijoTernario.lean) concluye por unicidad.

[EmpalmePerfil](EmpalmePerfil.lean) formaliza las condiciones sobre la palabra y la equivalencia completa. Pasarlas junto con la divisibilidad equivale a que r sea una [candidata](CandidatasPerfil.lean) y s=T^h(r). Por ello Collatz equivale a que para todo A natural exista K tal que en todas las filas, escalas k≥K y parejas aceptadas con corte a se cumpla

    3^s(a,r) r > 2^a A,

donde s(a,r) denota el peso de los primeros a pasos de r. El crecimiento de esos cortes sigue abierto.

## Cuántas continuaciones sobreviven

**Prueba escrita.** Para cada U, la regla de reconstruir la entrada de V en [1,2^L) y generar V desde ella deja a lo sumo una continuación. Aquí se puede omitir por completo la comprobación de (1) en la primera mitad. El recorte t depende sólo de fila y escala, de modo que la cuenta vale incluso al reunir todos los posibles cortes a. A lo sumo 2^h palabras de longitud j sobreviven.

Sobre la ley uniforme en palabras distintas de longitud j que admiten algún perfil, la [cota inferior del recuento](FILTRO_CAMALEONAS.md#cuántas-palabras-pasan) da una proporción superviviente a lo sumo

    j(j+1) · 2^(−0,31j).

La cota anterior para la diferencia modular era j(j+1)·2^(2−0,06j). Son dos cotas superiores en el mismo conjunto. No se afirma que su cociente mida una mejora observada. La nueva prueba sigue conservando **todas** las candidatas. El recuento no describe la distribución de los orígenes pequeños.

## Un hueco entre dos lecturas

Sea M natural fijo. Para toda candidata con T^a(y)≤2^M y k≥50(30000+120M), [VentanasPerfil](VentanasPerfil.lean) da dos tramos disjuntos. Esta vez los extremos dependen de a.

| Tramo de U | Qué determina |
|---|---|
| [0,i), con i=⌊3a/8⌋ | El origen y en [0,2^i) por sus paridades. |
| [t′,h), con t′=⌊2a/5⌋ | La entrada Y en [0,2^L) por los últimos E impares. |

El hueco [i,t′) tiene longitud al menos ⌊k/2000⌋. En efecto, t′−i≥⌊a/40⌋ y 50a≥k. Para la primera lectura, sea v=s(a,y). Por el producto, 3^v y≤2^(a+M). Como 3^12>2^19,

    2^(95v) y^60 ≤ 2^(60(a+M)).

La franja da 5v≥2a−768. Para a≥30000+120M se obtiene 60(a+M)<95v+60i, de donde y<2^i. Las primeras i paridades determinan su clase módulo 2^i y por tanto el propio y. Para la segunda lectura, la franja da s(t′,y)≤2t′/5. Restando esta cota de qk−(j−h) y usando a≤(d+2)k, quedan al menos E impares. Se aplica la misma unicidad ternaria.

En caso de fallo de Collatz, los [testigos fijos](EquivalenciaCortes.lean) tendrían un mismo valor x en el corte. Bastaría elegir M con x≤2^M para obtener estas lecturas a escalas arbitrariamente grandes. **El hueco no se puede rellenar a voluntad.** Una vez fijado y, la iteración fija cada una de sus entradas. Tampoco se deduce independencia probabilística entre los tramos. Falta excluir que la iteración desde el origen reconstruido y la lectura ternaria sigan siendo compatibles con un mismo x a esas escalas.

La comparación de dos fases lleva a un [plazo de reunión y una cota para todos los giros](ciclos/GIROS_CAMALEONAS.md). La primera parte del plazo sirve para cualquier par positivo. En un ciclo se puede acotar además la razón de las dos entradas, porque hay una fase donde se invierte su orden.

## Control independiente

Desde esta carpeta se ejecuta

    python3 -B control_empalme_camaleonas.py --hasta 10 --escalas 2 3 8 --ventanas 0 10 20

La [evidencia](evidencia_empalme_camaleonas.txt) abarca cada palabra de longitud 0 a 10, cada sufijo y cada E desde cero hasta el peso del sufijo. Se cotejaron 67 584 combinaciones. La salida real era menor que el módulo en 7941. Con E positivo hubo 39 162 salidas fuera del intervalo que difieren de su representante. Las otras combinaciones corresponden a E=0, módulo uno.

En las tres filas para k=2,3,8 se probaron por separado perfiles de origen grande y salidas pequeñas desde 1. Para M=0,10,20 se construyeron prefijos inversos reales que llegan a 2^M en a=30004,31204,32404 pasos con 2a−5v=768. Ahí la segunda lectura se ensayó hasta el propio corte a, con E=M+1. Los huecos midieron 750, 780 y 810 pasos. Estos ejemplos prueban las rutinas de recuperación, sin presentar ninguna candidata completa de origen pequeño.

El [control del frente](comprobar_clases.sh) verifica los tres módulos de esta nota y compara la salida de Python. En Lean 4.32.2 las once consultas de axiomas en esos módulos no usan sorryAx.
