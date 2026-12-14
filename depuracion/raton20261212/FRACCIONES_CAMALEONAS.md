# Camaleonas · Diferencias dispersas y la fracción 4/11

[Dos mitades](MITADES_CAMALEONAS.md) · [Marcas](RANGOS_CAMALEONAS.md) · [Tres niveles](TRES_NIVELES.md) · [Control independiente](control_fracciones_camaleonas.py) · [Salida](evidencia_fracciones_camaleonas.txt)

**Hay dos pares de bloques que se pueden mezclar en cualquier orden.** Dentro de los bloques difieren exactamente la mitad de las marcas. En los tres niveles de peso, con las cantidades y el final que se especifican abajo, cada mezcla cumple la cota de Rozier con C=0 desde k=1. La prueba y la exclusión de los dos criterios anteriores están formalizadas en Lean 4.32.2, sin abc ni Evertse.

Usamos T(z)=z/2 si z es par y (3z+1)/2 si es impar, sobre enteros positivos, sin detenerse en 1. En j pasos se leen las paridades de las entradas 0,…,j−1. El peso s(j,x) es la cantidad de unos. En cada mitad se numeran los impares desde 1 y se marcan los pares con cero. Se comparan las marcas en la misma posición relativa. No se presupone distribución de los orígenes ni del orden.

Fijamos (u,q) en {(654,412),(569,378),(449,330)}, k≥1, j=uk y Q=qk=s(j,x). Sean h=⌊j/2⌋ e y=T^h(x). Si j es impar, la última entrada cuenta para Q y queda fuera de la comparación. La conclusión de los criterios efectivos de esta nota es

    x^12 ≥ 2^(5h),     x ≥ 2^(⌊9u/50⌋ k) ≥ 2^((1−H(q/u))uk).

La segunda comparación usa las tres desigualdades enteras de [entropia_fila](ReduccionMitades.lean). H es la entropía binaria de la [hipótesis 2.3 de Rozier](https://www.ipgp.fr/~rozier/pub/LBHv4.pdf#page=4). Siguen abiertas la hipótesis general y la convergencia universal.

## Cómo funcionan los bloques

Para una palabra U de longitud L y peso P, la identidad afín es

    2^L T^L(x) = 3^P x + B(U),      B(U) = Σ 2^i 3^(unos posteriores a i).

La suma incluye sólo las posiciones i con bit uno. Si U y V tienen igual longitud y peso, la diferencia inicial D=x−y se transforma en D' según

    2^L D' = 3^P D + B(U)−B(V).

En la tabla la primera palabra va en el recorrido de x y la segunda en el de y.

| Par | U | V | L | P | B(U) | B(V) | Marcas distintas |
|---|---|---|---:|---:|---:|---:|---:|
| A | 000110 | 001100 | 6 | 2 | 40 | 20 | 3 |
| B | 1110 | 1101 | 4 | 3 | 19 | 23 | 2 |

En A la diferencia pasa a (9D+20)/64 y en B pasa a (27D−4)/16. Las dos funciones fijan 4/11. Por tanto, para **cualquier concatenación** de longitud total L y peso P en cada lado,

    2^L (11D'−4) = 3^P (11D−4).

Así 2^L divide a 11D−4. Ese entero no puede ser cero. El entero D debe satisfacer |D|≥(2^L−4)/11. Aunque los pesos por bloque varíen y haya desacuerdos continuos, las contribuciones se combinan exactamente.

El [transporte general](TransporteRacional.lean) admite incluso cambios de numerador. Para pasar de a/b a c/b, con b natural positivo, se comprueba

    3^P a + b(B(U)−B(V)) = 2^L c.

Multiplicar y restar da 2^L(bD'−c)=3^P(bD−a). Los pasos se concatenan cuando coinciden los numeradores de salida y entrada. Basta exigir que b no divida al numerador inicial para excluir la anulación. Omitir la comprobación de no anulación sería incorrecto. Los orígenes 1 y 2 leen los bloques 10 y 01 indefinidamente, con diferencia fija −1.

## Una familia en cada nivel y escala

Tomemos p=Q/2, que es entero. Construimos

    A₀=⌊(3h−4p)/10⌋,       B₀=⌊(3p−h)/5⌋,
    L=6A₀+4B₀,              P=2A₀+3B₀.

Se usan A₀ copias de A y B₀ copias de B. En ambas mitades se termina con p−P unos y luego h−L−(p−P) ceros. Si j es impar se añade un último cero. En las tres filas A₀ y B₀ son positivos, 0≤h−L≤9 y 0≤p−P≤h−L. [ParesOnce](ParesOnce.lean) comprueba estas cuentas, la realización por orígenes positivos coprimos con 3 arbitrariamente grandes y el resultado para **todo** origen que realice la palabra.

Al volver al mismo peso en cada corte, las marcas se desplazan en igual cantidad en los dos lados. Difieren en exactamente L/2 sitios y coinciden en la terminación. Por ello se supera h/10 y es imposible una coincidencia continua de 4h/5. Ambas exclusiones están demostradas en [DispersionOnce](DispersionOnce.lean). Los dos criterios previos de comparación de mitades dejan fuera toda esta familia.

| u | k | h | A₀ | B₀ | Diferencias | Órdenes posibles |
|---:|---:|---:|---:|---:|---:|---:|
| 654 | 1 | 327 | 15 | 58 | 161 | más de 2^50 |
| 569 | 1 | 284 | 9 | 56 | 139 | más de 2^34 |
| 449 | 1 | 224 | 1 | 54 | 111 | 55 |

Son exactamente C(A₀+B₀,A₀) órdenes. La primera palabra de A empieza con cero y la de B empieza con uno, de modo que la lectura del primer lado determina el orden sin ambigüedad. La cantidad crece exponencialmente en k. Por ejemplo, permutar independientemente cada pareja AB o BA da al menos 2^mín(A₀,B₀) palabras. Este recuento es una deducción escrita. No se atribuye a la familia una densidad positiva.

## Criterio aritmético para cualquier par de mitades

Sea 0≤L≤h. Sean r,d enteros no negativos tales que

    2s(h,x) ≤ Q+d,                   5(h−L+r+d) ≤ 2h.

Supongamos que para algunos a entero y b natural se cumple

    0 < b ≤ 2^r,    |a| ≤ 2^r,      2^L ∣ b(x−y)−a ≠ 0.

La última expresión exige tanto divisibilidad como no anulación. Para dos palabras de igual peso en el prefijo de longitud L se puede usar d=h−L. En la familia anterior valen r=4 y d≤9. La prueba formal de la cota siguiente está en [FraccionMitades](FraccionMitades.lean).

Primero 2^L≤2^(r+1) máx(x,y). Por otro lado, para M=máx(2^h,3^s(h,x)) las [cotas del producto](TamanoMitades.lean) dan

    M^6 ≤ 2^(7h+6d+4),     2^(h+L) ≤ 2^(r+1)(Mx+3^h).

Si Mx≤3^h, al elevar a 17 y usar 3^17≤2^27 se llega a 7h≤17(h−L+r)+34. Es imposible pues h≥224 y h−L+r≤2h/5. Si Mx≥3^h se acota la suma por 2Mx, se eleva a 12 y se cancelan las potencias de dos. Así

    x^12 ≥ 2^(10h−12(h−L+r+d)−32) ≥ 2^(5h).

La desigualdad sobre L,r,d es suficiente. No se afirma que sea óptima ni que todo par disperso proporcione tales a,b.

## Comenzar dentro de las mitades

Se puede comprobar la congruencia en las entradas T^t(x), T^t(y) sobre L posiciones con t+L≤h. Si ambos prefijos de t pasos tienen peso a lo sumo f, se imponen las dos condiciones

    5(r+2)+3t < 5L,       5(h−t−L+r+1+2f+d) ≤ 2h.

En efecto, 2^t máx(T^t(x),T^t(y))≤2^(2f) máx(x,y)+3^t. Si el primer sumando es menor o igual que el segundo, la divisibilidad da 2^(t+L)≤2^(r+2)3^t. Elevar a 5 y usar 3^5≤2^8 contradice la primera condición. En el otro caso resulta 2^(t+L)≤2^(r+2+2f) máx(x,y). Se aplica la cuenta anterior con longitud t+L y exponente r+1+2f. Véase [FraccionInterior](FraccionInterior.lean).

### El intercambio cada veinte posiciones

En el [ejemplo disperso anterior](MITADES_CAMALEONAS.md#mismo-peso-mismo-número-de-diferencias-y-distinta-cobertura) hay N=⌊h/20⌋ parejas 10 frente a 01. Los huecos comunes empiezan con z=h−p−N ceros seguidos de unos. Tomamos n=⌈z/18⌉, t=20n y L=20(N−n). Cada prefijo de t pasos tiene peso f=19n−z porque ya absorbió los z ceros de los huecos. A partir de ahí quedan N−n bloques completos con dieciocho unos después de la pareja. Cada uno tiene peso 19 y diferencia de restos −3^18. Fijan la fracción

    a/b = 3^18 / (3^19−2^20).

Se tiene 0<a<b≤2^31. Con r=31 y d=0 se cumplen las dos condiciones interiores en las tres filas desde k=1. Por ejemplo, con 654 pasos y 412 impares, t=120, L=200, f=9. El teorema [cada_veinte_desde_uno](CadaVeinte.lean) comprueba la implicación a partir de la forma de la cola y los pesos. La identificación de los huecos del generador con esa forma se acaba de dar por escrito. El control también coteja los bits producidos por el generador anterior.

El [numerador variable](FILTRO_CAMALEONAS.md) compara también palabras de pesos distintos. El nuevo criterio de divisibilidad reconoce una diferencia modular pequeña. Por sí solo no da una cota de tamaño para el origen.

## Reducción y límite

[RestosMitades](RestosMitades.lean) combina el tramo común de cuatro quintos con los dos criterios de fracciones. Para probar Collatz basta que para cada A,B naturales exista un mismo k≥B en las [tres filas](TRES_NIVELES.md) tal que, para los x positivos coprimos con 3 de peso qk que queden fuera de los tres criterios efectivos, se verifique

    3^(wk) x > 27 · 2^(dk) A.

Aquí d,w son los parámetros de la tabla de los tres niveles, independientes del margen d usado antes. Esta reducción está comprobada sin hipótesis diofántica. Si además se usa la estimación de Evertse de la [prueba anterior](MITADES_CAMALEONAS.md), se pueden excluir también las diferencias cubiertas por D intervalos de longitud total ≤h/10 para D fijo. Sigue pendiente demostrar la condición sobre las trayectorias restantes.

El [control con enteros y fracciones](control_fracciones_camaleonas.py) recorre todos los pares ordenados del mismo peso en longitudes de 1 a 10. Calcula los restos por posiciones, obtiene los orígenes por levantamiento de paridad y comprueba las transformaciones con iteración directa. Entre 250 952 pares hay 248 370 con punto fijo no entero y 24 con punto fijo 4/11. Que el punto fijo sea fraccionario no garantiza que su tamaño cumpla el criterio. Se ensayaron también tres órdenes y el ejemplo cada veinte para cada fila y cada k en {1,2,8,20}.

    python3 -B control_fracciones_camaleonas.py --hasta 10 --escalas 1 2 8 20

El [control del frente](comprobar_clases.sh) compara la [salida](evidencia_fracciones_camaleonas.txt) y revisa los axiomas de los módulos Lean.
