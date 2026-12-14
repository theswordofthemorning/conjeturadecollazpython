# Doce orígenes antes de la salida y el primer encuentro con un menor

[Construcción](FRONTERA_DOBLE.md) · [Inventario](inventario_doce.py) · [Salida del inventario](evidencia_doce.txt) · [Prueba de las ocho posiciones](salida_doce.py) · [Cotejo](evidencia_salida_doce.txt) · [Lean](SalidaDoce.lean)

## El resultado para la copa

En el atajo positivo T, cada par se divide por dos y cada impar va a (3n+1)/2. Un encuentro de x con m significa Tⁱ(x)=Tʲ(m). Los índices arrancan en cero. Se admite **cualquier entero positivo m**.

Sea a≥110. Tomar u≥2²¹ divisible por 3^(a+12) y poner

    x = 786427 + 8⁶u,       y = T¹⁸(x) = 1594318 + 9⁶u,
    Y = y+1 = 2ᵃq con q impar,       Q = 3ᵃq.

Se fijan seis vueltas de −5 y luego exactamente a entradas impares. Así x es 91 mod 96, una de las [diez clases](TRES_UNOS.md#la-condición-sobre-el-tres-y-el-cambio-de-base), y T^(18+a)(x)=Q−1. En esta nota la cota del visitante es **j≤a+6**.

Hasta i=18+a sólo doce orígenes m≤2x+1 llegan a la trayectoria dentro del plazo. El menor es x. En los siete pasos siguientes **ningún m<x** llega. En el octavo, o sea i=a+26, la lista de visitas con m<x es la siguiente. Cada fila da todas las parejas (j,m) del resto indicado.

| Q mod 256 | j | m |
|---:|---:|---|
| 43 | a+5 | 3Y/8−1 |
| 43 | a+6 | Y/4−1 |
| 129 | a+2 | 27Y/64−1 |
| 129 | a+3 | 9Y/32−1 |
| 129 | a+4 | 3Y/16−1 |
| 129 | a+5 | Y/8−1, 3Y/8−2, 3Y/8−1 |
| 129 | a+6 | Y/4−2, Y/4−1 |
| otros 126 restos impares | | ninguna |

Por ejemplo, para 129, elegir el visitante que llega más pronto da un m mayor que el de menor tamaño. Ambos se unen en el mismo vértice. [Lean](SalidaDoce.lean) verifica los encuentros con Y/4−1 en 43 y con Y/8−1 en 129, incluido el orden. La exhaustividad y la primera llegada tienen prueba escrita apoyada en cómputos enteros.

**Ley del parámetro.** Se fija a antes de tomar densidad natural relativa entre los u admisibles. Cada posible Q impar módulo 256 prescribe una clase de u módulo 2^(a+8), porque 9⁶ y 3ᵃ son impares. Es compatible con la condición ternaria por el teorema chino del resto. La parte que recibe algún menor en esos ocho pasos tiene densidad relativa 2/128=1/64. No se está contando sobre todos los 91 mod 96, todos los imitadores de −5 ni los 6815 residuos abiertos del certificado original.

## El inventario previo

Más generalmente, tomar los x de la [frontera doble](FRONTERA_DOBLE.md#construir-x) con H≥15 y D≥5. Los únicos m≤2x+1 que se reúnen con x dentro de esos plazos son

    Tⁱ(x) para i en {0,1,3,4,6,7,9,12,15},
    2x,   (4x−1)/3,   2x+1.

Se conocen incluso las diferencias j−i para cualquier reunión en la ventana. Para m=Tᵉ(x) se tiene j−i=−e. En las otras tres posiciones valen 1, 2 y 1. La construcción usa una referencia distinta de la del [inventario previo de cuatro orígenes](../revision20261210/VENTANAS_SIN_MENORES.md).

**Prueba.** Repetir la separación y la cota de la [caja](FRONTERA_DOBLE.md#una-comprobación-independiente-de-ambos-presupuestos), suprimiendo la exigencia de que m termine en 111. La desigualdad 0<a₀<1572863 sigue intacta. Al examinar ahora todos los 1572862 orígenes positivos, el único valor que se alcanza en los intervalos es z=1594318 y se llega a él desde exactamente doce orígenes. El [listado completo](evidencia_doce.txt) da a₀, t, s, j−i y la pendiente. Un cálculo por inducción hasta el primer descenso y otro por rachas de divisiones con memoria compartida dan la misma lista. Ninguna trayectoria supera 333 pasos hasta 1. El tope de ejecución produce un error si una ruta queda incompleta.

Como v=0, de cada fila se recupera m=a₀+2ᵗ9⁶u/3ˢ y j−i=t−18. Las nueve filas de t≤18 son los nueve iterados indicados por traslado desde x₀=786427. Las otras tres dan los visitantes que llegan en uno y dos pasos a x y el visitante de cinco pasos al cuarto sitio. Las pendientes son crecientes en la tabla salvo las dos últimas que empatan en 2, con términos iniciales distintos. Se comprueba así el orden para todo u. La lista también se realiza entera por esos recorridos directos. En particular x es el menor. Tomar H=18+a y D=a+6 da la afirmación inicial.

## Después de la cima toda visita corta exige copiar una racha

Fijar ahora 1≤r≤8. El sitio de x es N=Tʳ(Q−1). Supongamos que Tʲ(m)=N, con m<x y j≤a+6. Se usará varias veces

    (27/64)Y < x < x+1 < Y/2,

que se obtiene de x=(8/9)⁶(Y+4)−5 y Y≥2¹¹⁰.

**Longitud y pares.** Como N+1>Q/256 y Tʲ(m)+1≤(3/2)ʲ(m+1), resulta (3/2)^(a−j)<128 y j≥a−11. Si hay e entradas pares desde m, entonces

    2ʲN = 3^(j−e)m + C,       0≤C≤3ʲ−2ʲ.

El máximo del término independiente se obtiene eligiendo la fórmula impar en cada paso. Así m≥(2/3)ʲ3ᵉ[N+1−(3/2)ʲ]. Como 256(3/2)^(a+6)/Q≤2916/2ᵃ<1/3, el corchete supera (2/3)Q/256. Para e≥7 ya se tendría m>(2/3)⁶·3⁷·(2/3)Y/256=Y/2. Por tanto **e≤6**.

**Comparar los últimos r pasos.** Escribir t=j−r y W=Tᵗ(m). Sean s,p las cantidades de impares en los respectivos tramos de r pasos desde Q−1 y W, y C,C′ sus aditivos en denominador 2ʳ. Entonces

    W = 3ᴬq + c,       d=p−s,       A=a−d,
    c = (C−3ˢ−C′)/3ᵖ,      |c|≤2·3⁸.

A≥a−8 y c es entero. Al invertir desde W los primeros min(t,A) pasos del camino hacia m, se puede invertir la misma palabra desde c. En efecto, antes de cada inversión impar la diferencia aún es múltiplo de tres. Cada inversión par duplica la magnitud de la referencia, y cada impar w↦(2w−1)/3 la acota por max(1,|w|). La magnitud nunca sobrepasa 2⁶·2·3⁸.

En esos min(t,A)≥a−19≥91 pasos inversos hay a lo sumo seis duplicaciones. Alguna de las siete rachas tiene al menos trece inversiones impares consecutivas, pues 7·12+6=90. Al inicio de esa racha 3¹³ divide w+1. El límite de magnitud da |w+1|<3¹³. Por tanto w=−1. Al volver hacia delante las paridades son válidas también para la referencia, y T(−1)=−1. Esto fuerza **c=−1**.

## Qué puede ocurrir en ocho pasos

Queda W=3^(a−d)q−1. Para decidir los valores posibles de d se ensayan sólo residuos binarios. Para z positivo impar, definir

    firmaᵣ(z) = (peso de z−1 en r pasos,  2ʳ Tʳ(z−1) − 3^(peso)·z).

En el segundo término se resta el producto de 3 elevado al peso por z. La firma es periódica módulo 2ʳ por el traslado afín. Si firmaᵣ(Q)=(s,b), ensayar p=0,…,r y el único w impar de 1 a 2ʳ−1 con w≡3^(s−p)Q mod 2ʳ. Hay reunión de los dos extremos exactamente cuando firmaᵣ(w)=(p,b). Es necesario por la fórmula de W y suficiente porque los términos principales 3ᵖ(W+1) y 3ˢQ coinciden.

El [conteo](evidencia_salida_doce.txt) también se hizo agrupando todas las palabras por el par (3ᵖw mod 2ʳ,b). En r≤7 nunca se tiene d≥2. En r=8 sólo aparecen

    Q≡43    con d en {−1,0,1,2},
    Q≡129   con d en {0,1,2,3}

entre los casos que admiten d≥2. Queda comprobar cuánto cuesta llegar a W.

## Agotar todos los visitantes a cada extremo

Escribir U=2ᴬq=Y/2ᵈ. Para t≤A, la desigualdad Tᵗ(m)+1≤(3/2)ᵗ(m+1) da

    m+1 ≥ (3/2)^(A−t) U.

En particular d≤1 es imposible en este caso. Para t>A poner l=t−A, con 1≤l≤6−r+d. Al invertir los últimos A pasos desde W, la [comparación con −1](FRONTERA_DOBLE.md#separar-las-dos-partes-de-cualquier-camino-visitante) da

    Tˡ(m) = 3ᵛU−b,        1≤b≤2ᵛ,

donde v es la cantidad de pasos pares en ese tramo. Con v=0 queda U−1. Con v=1 se tiene b=2, pues al duplicar −1 se obtiene −2 y desde allí no existe inverso impar entero.

- Si d<0 entonces r≥2, pues Q−1 es par. Se tiene l≤3 y U≥2Y. Luego m+1≥(2/3)³·2Y>Y/2.
- Para d=0 o 1 se tiene l≤5. Si d=1 se usa de nuevo que r≥2, ahora porque W es par. Con v≥2 la cota m+1≥(2/3)⁵(9Y/2−3)>Y/2 excluye la visita. Con v=1 el sitio 3U−2 es 1 mod 3, así que su último padre es el doble. Entonces m+1≥(2/3)⁴(6U−3)>Y/2.
- Con v=0 y d=0 se habría llegado a y en l pasos, excluido por el inventario previo. Con v=0 y d=1, U−1=Y/2−1 es múltiplo de tres porque Y≡2 mod 3. Sólo tiene predecesores pares, todos mayores que x.

**Quedan d=2,3 y r=8.** Para t≤A, al invertir t pasos la fórmula exacta es

    m=3ᵛ(3/2)^(A−t) U − b,       1≤b≤2ᵛ.

Con d=2, la cota de tamaño permite sólo v=0 y A−t=0 o 1. Con d=3 permite v=0 y 0≤A−t≤3, o v=1 con t=A. En efecto, el primer caso excluido con v=0 en d=2 ya da 9Y/16−1 y en d=3 da 81Y/128−1. Con v=1 el primer exceso en d=3 da 9Y/16−2. Con v≥2 se supera Y/2 incluso en U=Y/8. Todos los permitidos se realizan. Para v=0 basta una racha de t impares, y para v=1 se toma 3U−2, una mitad y A−1 impares.

Para t>A sólo queda d=3 y l=1. Con v=0 el sitio U−1 es múltiplo de tres y su único padre es 2U−2. Con v=1 el padre de 3U−2 es 6U−4, demasiado grande. Con v≥2 incluso (2/3)(9U−3)>Y/2. Sustituyendo j=t+8 se obtiene la tabla de la primera sección, incluidos los dos visitantes consecutivos en cada uno de los dos últimos relojes de la fila 129.

## Verificación y próximos casos

Desde esta carpeta, con las dependencias de Lean de [tres unos](TRES_UNOS.md#reproducción) ya compiladas en LEAN_PATH.

```sh
python3 -B inventario_doce.py --tope 800
python3 -B salida_doce.py --longitudes 110 111 150 256 --representantes 2
lean SalidaDoce.lean
```

El segundo control retrocede físicamente desde 8192 sitios en enteros positivos. Una rama sólo se descarta si Tⁿ(m)+1≤(3/2)ⁿ(m+1) excluye todos los m<x con el tiempo restante. La tabla modular por sí sola no descarta otras ramas. La prueba de c=−1 es lo que obliga a consultarla.

El [estudio de ventanas crecientes](ALCANCE_DOCE.md) trata las 126 salidas restantes en densidad y conserva el presupuesto a+6. Queda ampliar ese presupuesto y estudiar las referencias ternarias distintas de la elegida.
