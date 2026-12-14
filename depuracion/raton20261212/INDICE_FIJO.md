# Oscilación del primer encuentro con el multiplicador fijado

[Mínimos sobre vecinos](MARGEN_SEPARACION.md) · [Pregunta de Omar y Claude](PRUEBA_MERSENNE.md) · [Control por residuos](control_fijo.py) · [Salida](evidencia_fijo.txt)

## Qué cambia

Antes se elegía t para cada profundidad s. Ahora se prescribe **un solo t impar positivo para toda la prueba**, incluso t=1. Sólo varía s. Se usa T(n)=n/2 en los pares y (3n+1)/2 en los impares positivos, incluso tras llegar a 1. Los tiempos i,j≥0 son independientes. El coste de una reunión es max(i,j) en pasos de T.

    s=815+2r,     m=s+57=872+2r,     r≥0,
    j₀=12+2^s t,  y=Y(j₀)=27·2^54·9^j₀−16180,   R(y)=9y+2,
    B=56+2^(s+1)t,    Z_B=3^B−1.

**Teorema.** Para cada t impar positivo ocurren las dos cosas siguientes.

1. Existe a<2^38 tal que para todo r=a+2^38 h, h≥0, el coste mínimo entre y y R(y) es **m+40**. Para Z_B y Z_(B+4) es **s+43**. En ambos casos los dos relojes iguales alcanzan el mínimo.
2. Dado cualquier k≥3 existe a con k−3≤a<k−3+2^(k−2) tal que para todo r=a+2^(k−2) h, h≥0, **ninguno de los siete** Rᵈ(y), 1≤d≤7, se reúne con y con ambos relojes ≤m+k. Z_B y Z_(B+4) tampoco se reúnen con ambos relojes ≤s+3+k.

[pronto](IndiceRapido.lean), [demora y oscilacion](IndiceOscila.lean) en Lean 4.32.2. Para todo t positivo se puede extraer su potencia de dos y sumarla a s antes de aplicar el teorema. Los rangos y la paridad de s se refieren entonces a esa profundidad efectiva.

Así, para el primer salto, el límite inferior del exceso sobre m es 40 y el superior es infinito, entendiendo el coste como infinito si nunca hay reunión. El mínimo sobre t de la [nota anterior](MARGEN_SEPARACION.md) da la cota inferior universal para estos s impares. Para los siete saltos el exceso también es arbitrariamente grande. Para k≥11 el primer r de la segunda progresión da s<2^k, por la cota de a. Hay por tanto retrasos superiores a log₂ s en una sucesión no acotada de profundidades. Estas exclusiones de plazo no prueban que falte la reunión en tiempo ilimitado.

## De dónde sale la libertad si t ya está fijado

Definimos el cociente entero Q y el parámetro z por

    9^(2^s t)=1+2^(s+3)Q(s,t),
    z(r,t)=3^(453+r) Q(815+2r,t).

Al elevar al cuadrado,

    Q(s+1,t)=Q(s,t)+2^(s+2) Q(s,t)^2.

Por tanto Q se estabiliza módulo 2^k desde s≥k−2. Además Q(1,t)≡5t módulo 8, por 81=1+16·5. El residuo de z es impar. Al avanzar una unidad en r se multiplica por tres módulo 8. Al avanzar 2i unidades a partir de s≥k−2 se multiplica por 9^i módulo 2^k. Las potencias de nueve recorren los residuos 1 módulo 8, con período 2^(k−3) para k≥3. [clase](IndiceFijo.lean) usa el logaritmo modular ya certificado en el laboratorio.

En dos valores sucesivos de r se alcanza uno de los residuos {1,7} y uno de {3,5} módulo 8. Una vez elegido el residuo bajo, se pueden imponer todos los demás bits hasta k−1 avanzando de dos en dos. Eso da período 2^(k−2) en r.

## El estado que se repite

En el paso 872 el origen Y(12) está en 2 y tiene peso 426. Sus siete candidatos están en 1. Los pesos de los candidatos más 2d, menos el peso del origen, son por orden de d

    g = 20, 20, 9, 9, 63, 25, 36.

Dos pasos conservan las posiciones y añaden uno a los ocho pesos. [base y vuelta](IndiceFijo.lean). Como y−Y(12)=2^m·27·9^12 Q(s,t), al tiempo m el par real es

    A=2+z,     B'=1+3^g z.

Sea u el peso de A y w el de B' durante otros k pasos. El objetivo de alineación se reduce a Tᵏ(A)=Tᵏ(B') y u=w+g. [traducir](IndiceRapido.lean).

Para obtener el primer salto en k=40 se usa g=20. Los dos residuos

    458195247513 ≡ 1 mod 8,    836353260175 ≡ 7 mod 8

dan alineación por cálculo del núcleo de Lean. Al añadir múltiplos de 2^40 a z se conserva la alineación. El argumento anterior alcanza uno de los dos para cualquier t impar fijo. El [mínimo previo](MargenY.lean) excluye toda cita anterior con d=1.

## Por qué la demora vale para relojes independientes

Cuando k≤s+2, la magnitud de Q permite aplicar [separar](MargenSeparacion.lean) sin usar una cota externa. Basta D=3^(2N), N=m+k+14. Dos coeficientes enteros diferentes de tamaño ≤D distan al menos uno. Con 2·2^s≥10s+307 y t≥1 se obtiene

    Q(s,t) ≥ 3^(8s+300+s+3),
    D·2^(m+k) R⁷(Y(12)) < 3^m·27·9^12 Q(s,t).

La segunda desigualdad utiliza R⁷(Y(12))≤3^100. [enteros y grande](IndiceOscila.lean). Si hubiera reunión con ambos tiempos ≤m+k, éstos coincidirían y los pesos estarían ajustados. Se puede prolongar la igualdad hasta m+k. Por eso basta excluir la alineación de A y B' al cabo de k pasos. La elección r≥k−3 asegura k≤s+2.

## Las dos imitaciones

Se impone z≡−3 o −5 módulo 2^k, según cuál de los residuos 5 y 3 esté disponible. Escribimos z=2^k n−c con c=3 o 5 y n≥1.

- Para c=3 se tiene A=2^k n−1. Al paso k vale 3^k n−1 y u=k.
- Para c=5 se tiene A=2^k n−3. Los primeros tres pasos siguen a −3, −4, −2 hasta −1. Tras ellos se está en 2^(k−3)·3n−1. Al paso k se tiene 3^(k−2)n−1 y u=k−2.

La desigualdad [distancia](IndiceLento.lean) se prueba sobre naturales, por inducción en k. Si Tᵏ(x)+1=3^w N, con w salidas impares, entonces

    2^k N ≤ x+2^(k−w).

En el paso par la distancia admisible se duplica al retroceder. En el impar se usa 1+2·2^e≤3·2^e para e≥0.

Una alineación exigiría Tᵏ(B')+1=3^w(3^g n). Sustituyendo B'=1+3^g(2^k n−c), resultaría

    c·3^g ≤ 1+2^(k−w).

Si c=3, k−w=g. Si c=5, k−w=g+2. Las dos desigualdades son imposibles para g≥1, que cubre simultáneamente los siete saltos. [obstaculo](IndiceLento.lean).

Finalmente T^54(y)=Z_B y T^54(R(y))=Z_(B+4). Las reuniones construidas son simultáneas después de esos 54 pasos. Toda reunión más breve entre las Z daría otra entre las Y sumando 54 a ambos relojes. [desde_z y oscilacion](IndiceOscila.lean).

## Verificación y alcance

El [control](control_fijo.py) contrasta siete t, cuatro copias de cada progresión y once márgenes desde 3 hasta 817. Usa exponenciación modular y comprueba la recurrencia del cociente. Con t=1, un ejemplo de clase rápida es s=51 692 265 307 módulo 2^39. Para k=40, una clase lenta es s=294 299 197 317 módulo 2^39. Se toma el representante indicado o una copia posterior. Los residuos explícitos son cálculos reproducibles. Lean certifica la existencia de las progresiones y las cotas sin tomar esos valores de Python. Los axiomas de `FijoP.oscilacion` son propext, Classical.choice y Quot.sound.

Las Z son las salidas de la subida inicial de los Mersenne. Los tiempos del teorema no incluyen esas subidas. No se ha probado la llegada a 1, ni la reunión para **cada** s. La [salida de la imitación](SALIDA_INDICE.md) muestra subprogresiones con demoras arbitrarias seguidas de reunión efectiva.
