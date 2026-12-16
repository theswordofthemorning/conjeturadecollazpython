# Ratón, Leonas, Cigarras y Vicuñas · Lo que una consulta menor aporta al prefijo alto

16 de diciembre de 2026 · [Visitante mínimo](ENTRADA_EXTERNA.md) · [Inducción](FALLO_MENOR.md) · [Lean](ConsultaAnterior.lean) · [Evidencia](evidencia_consulta_anterior.txt)

**En x=1944u+551, u≥0, basta que el segundo sitio baje al corte de un doceavo para resolver el paso de inducción.** La regla incluye al menos 2^(0,914h) ejemplos de cada franja suficientemente alta donde fallan simultáneamente la reunión directa hasta h, el doble descenso hasta h y la búsqueda de cualquier visitante de x bajo el corte con hasta ⌊h/100⌋ pasos propios.

Se usa T en positivos con n/2 para pares y (3n+1)/2 para impares, sin parar en 1. Poner R(x)=9x+2, x=9k+2 y llamar Bien(k) a la reunión de x con R(x) en dos relojes libres. El corte para un representante z es 12(z+1)≤x. En la afirmación asintótica 2ʰ≤k<2^(h+1).

## 1. Una consulta conocida en la inducción

Suponer Bien(l) para todo l<k. En k=216u+61 tomar l=128u+36, p=9l+2=1152u+326. Las identidades son

    R(p)=8(1296u+367),       T⁴(R(p))=1944u+551=x,
    T⁷(p)=81u+23,            12(81u+24)≤x.

El segundo camino pasa por 576u+163, 864u+245, 1296u+368, 648u+184, 324u+92 y 162u+46. Bien(l) une los dos caminos. Por la [base de la inducción](FALLO_MENOR.md#de-dónde-sale-el-doce), 81u+23 llega a 1. De ahí se deduce que x llega a 1. Si además R(x) alcanza algún z bajo el corte, llega a 1 por la misma base y se obtiene Bien(k).

En particular un primer fallo de Bien en esta progresión obliga a que R(x) permanezca siempre fuera del corte. La conclusión sobre x depende sólo de los índices menores. No se ha probado Bien(l) sin esa hipótesis. [Lean](ConsultaAnterior.lean) comprueba la implicación con la tabla de 87 hojas ya certificada.

## 2. Conservar el visitante mínimo en la misma progresión

Hay que demostrar que la nueva consulta sirve en los mismos ejemplos donde buscar directamente un visitante menor es insuficiente. Para imponer x≡−1 módulo 8 y k≡7 módulo 27 a la vez se necesita exactamente k≡61 módulo 216. La racha de impares impondrá la primera condición. Repetimos la [cuenta ternaria](ENTRADA_EXTERNA.md#1-un-conjunto-de-restos-ternarios-que-sirve-para-toda-la-racha) condicionando k≡7 módulo 27.

En la notación de esa cuenta, al terminar el impar inverso t+1 la semilla es −W+2^(E+1)(3k+1). Tiene ahora cuatro cifras ternarias fijas y luego cifras libres. Se puede tomar k=7+27v con v uniforme módulo 3ᵐ, para que todas las cifras necesarias estén disponibles. El objetivo de ganancia de la continuación es estrictamente mayor que 2ᴱ.

### Cuatro cifras fijas

Para y módulo 3ʳ definir B₀=1 y, con g el número de pares antes del próximo impar,

    Bᵣ(y) = Σ_{g≥0, 2^(g+1)y≡1 mod 3} (9/4^(g+1)) Bᵣ₋₁((2^(g+1)y−1)/3).

Se está sumando el cuadrado de la ganancia hasta agotar r impares. Si el umbral no se puede superar en los cuatro primeros impares, el primer cruce en las cifras libres da la cota de probabilidad B₄(y)·4^(−E). Si quedan menos pasos, extender la cuenta sólo añade posibilidades. Es suficiente la uniformidad hasta el número de cifras realmente necesario.

El [verificador con fracciones](control_consulta_anterior.py) usa el periodo 2·3^(r−1) de la potencia de dos módulo 3ʳ y suma la cola geométrica. Verifica 81 restos en la última fila y obtiene

    B₄(43)<0,14,     B₄(11)<0,18,     máximo B₄<28.

* E=0 corresponde al primer paso inverso impar en t=0. El destino es 43 módulo 81. Para superar uno con a lo sumo cuatro impares se necesitan a lo sumo dos pares. La primera espera admisible es uno o al menos tres. Con uno se llega a 57 módulo 27, múltiplo de tres, con ganancia 3/4.
* La rama de dos pares y un impar llega al centro de magnitud 3 y no tiene más hijos en el árbol de prefijos. El destino real es 173≡11 módulo 81 y el umbral es cuatro. Harían falta cuatro impares consecutivos, pero el primero deja resto 115≡1 módulo 3.
* Para E≥4 ni siquiera (3/2)⁴ supera el umbral. Los demás prefijos empiezan por al menos cuatro pares.

### Cargar los demás prefijos

Usar C(W)=120W+48 como en [el árbol de magnitudes](ENTRADA_EXTERNA.md#cuánto-cuestan-los-prefijos-inversos). Sea F(W) la masa de todos los prefijos desde W, incluido el nodo con peso uno, dando a cada par factor 1/4. Ya se sabe F(W)≤A(W)/90≤135W/90. Si los siguientes g pares antes del impar son de paridad fija y empiezan en g₀, la contribución desde g₀ es ≤C(2^g₀ W)/(90·4^g₀), por la suma de los hijos.

Desde 1, cuatro pares y un impar dan 11. Seis pares y un impar dan 43. Desde 11 el primer hijo es 15 con un par, sin más hijos. Desde 43 el primero es 29 sin pares. De ahí

    F(11) ≤ 1+1/4+C(88)/(90·64),
    F(29) ≤ 1+C(58)/(90·4),
    F(43) ≤ 1+F(29)+C(172)/(90·16).

El resto cuesta F(11)/4⁴+F(43)/4⁶+C(256)/(90·4⁸)≤5/192<0,027. Sumando los tres grupos, la proporción excluida es menor que

    0,14 + 0,18/16 + 28·0,027 = 3629/4000 < 0,91.

Esta última cifra es una probabilidad condicional finita. El exponente suficiente para la copa es una cantidad distinta.

## 3. Qué se gana a la vez

Fijar uno de los restos que sobreviven. En la [construcción binaria](ENTRADA_EXTERNA.md#2-orígenes-positivos-que-realizan-ese-resto) ahora se necesitan 2ⁿ valores separados por 3^(m+3) en k. Para m=⌊h/100⌋ y n=⌊0,984h⌋ caben para h grande porque log₂ 3<1,6 estrictamente. Se mantienen s=⌈0,011h⌉ impares iniciales y probabilidad 643/1000 de impar en las n−s entradas restantes. El coste constante adicional no modifica la cuenta. La racha da x≡−1 módulo 8, como se necesitaba.

En los ejemplos conservados se tiene wₙ(x)≤0,637h para h grande, por la misma concentración alrededor de 0,636639h+O(1). Además wₙ(x)−2−wₙ(R(x))>0,02h. Por tanto

    Tⁿ(R(x)) ≤ 19 · 2^(h−n) · 3^(2+wₙ(R(x))) ≤ 38 · 2^(0,995h),

usando 3^617<2^979. Esto cumple el corte para h suficientemente grande. Así la consulta del apartado 1 resuelve el paso de inducción para al menos 2^(0,914h) orígenes con visitante mínimo (2x−1)/3, sin descenso del propio x y sin reunión directa en h. El representante bajo el corte se obtiene pasando por una reunión menor cuyo tiempo se desconoce.

## 4. Cruce finito y límite

En h=20 hay 4854 índices de esta progresión. Con h pasos por sitio se observan 658 reuniones directas, 445 dobles descensos y 855 en la unión. La consulta anterior aporta 494 más, descontando ambos filtros, y deja 3505 sin decidir. En la franja completa de [1 048 576 orígenes](PREFIJO_IMPAR.md#5-qué-falta-en-la-copa) los pendientes bajan de 769 366 a 768 872 al incorporar esta sola regla. El recuento finito no impone el mínimo de visitante externo de la prueba asintótica.

El primer ejemplo nuevo es u=4868, x=9 463 943. Dentro de veinte pasos, R(x) llega a 631 642 en el paso 15 y x no alcanza el corte. Tampoco coinciden sus recorridos. La consulta de p=5 608 262 da el representante 394 331 en siete pasos desde p. Con más tiempo el par de p se reúne en 90 038 con relojes 44 y 44. El de x se reúne en 11 con relojes 107 y 145. Los teoremas ejemplo y sinVeinte verifican los cuatro recorridos y el filtro corto. [La ficha B26](tandas.json) guarda los dos encuentros y sus tramos hasta 1. El recuento de la regla sólo usa la hipótesis inductiva, sin cargar esos relojes largos al plazo del ensayo.

Falta tratar el segundo sitio cuando permanece alto y ampliar la tabla de consultas a otros restos. Un solo primer fallo de Bien impediría cerrar la inducción. Con [TablaMenor](FALLO_MENOR.md#reproducción) en LEAN_PATH ejecutar

    lean --version
    lean ConsultaAnterior.lean
    python3 -B control_consulta_anterior.py --alturas 5 6 7 8 10 12 15 16 17 20 23

Las dos identidades y la reducción de un primer fallo están formalizadas. La suma con fracciones es un cálculo exacto externo y la aplicación asintótica es escrita.
