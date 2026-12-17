# Ratón, Cigarras y Vicuñas · El coste en impares de conectar las ramas

17 de diciembre de 2026 · C252, B243 y A242 · [Desfase de los contactos](PUENTE_DESFASE.md) · [Reloj sesgado](RELOJ_SESGADO.md) · [Continuaciones reales](CONTINUACION_REAL.md) · [Lean](PesoPuente.lean)

**Conectar X con Y o Z exige más de 0,0205h impares en un sentido y más de 0,1375h en el otro**, si los contactos exteriores respetan los plazos de base y cada sentido dispone de hasta 1,2h impares. Esto vale para cualquier número de intermediarios y sin límite en sus fechas locales. En particular, no bastan r+1 impares por sentido. En la misma familia se prolonga la separación directa del par original hasta ⌊1,151h⌋.

## Ámbito y conclusión

En los positivos T divide el par por dos y transforma el impar x en (3x+1)/2. Se continúa tras 1. Se admiten fechas distintas desde cero. El peso wₖ(x) cuenta los impares de las k entradas anteriores a la fecha k.

Usamos la población y la [tabla de seis orígenes de C251](PUENTE_DESFASE.md#qué-se-cuenta). Para h=5n, n entero positivo, 0≤u≤9/40000 real fijo y F≥0 entero fijo,

    s=⌈2h/125⌉,    r=⌊3(h+5)/200⌋+1,    H=⌊122(h+5)/125⌋+1,
    Hᵤ=H+⌊uh⌋,    B=H+⌊9h/40000⌋+F+1,    R=B−s,
    16·2ʰ≤24t+19<32·2ʰ,    3^(r+4)∣t,
    z=9t+8=2ˢv,    v impar,    2³⁰∣3ˢv+1.

Escribir uᵢ=9i+7 e yᵢ=81i+64. Para 0≤d≤s−7 tomar m=3ᵈz/2^(d+7), K_d=64m−1, L_d=384m−2. Para un origen de alineación α el plazo de base es α+R. Las columnas de la tabla dan ese plazo y cada fila enumera los orígenes de un grupo.

| Grupo | B | B−d−1 | B−d |
|---|---|---|---|
| X | uₜ | u_{K_d} | |
| Y | yₜ | | u_{L_d} |
| Z | | y_{K_d} | y_{L_d} |

De aquí en adelante x es cualquier origen de X e y cualquiera de Y o Z, con plazos de base P y Q respectivamente. Los índices de ruta de ambos lados pueden diferir y se admiten todos los d. Escribiremos X₀=T^P(x), Y₀=T^Q(y), con Y₀ también para el caso Z. Sean

    A(k)=wₖ(X₀),    C(k)=wₖ(Y₀),    N=⌊0,175h⌋,    M=⌊0,79h⌋.

**Resultado.** En una subfamilia del mismo orden de [B242](PUENTE_DESFASE.md#b242--gastar-el-margen-de-los-niveles-después-del-último-bit-elegido), para h suficientemente grande, se cumplen a la vez las tres afirmaciones siguientes.

1. En todas las parejas, A(N)>0,0205h y N−C(N)>0,0375h. La primera cota cuenta impares y la segunda pares.
2. No hay encuentro hasta P+N y Q+N. Aun sin limitar las fechas, si hay encuentro y se han empleado desde los plazos de base hasta 1,2h impares en cada lado, entonces se han empleado más de 0,0205h en X y más de 0,1375h en el otro. Para una fecha anterior al plazo de base el coste adicional es cero.
3. Las dos cotas de impares se transmiten a los tramos de cualquier cadena de intermediarios en los términos de A242. Si la suma en cada sentido es ≤r+1, tal cadena queda excluida bajo los plazos exteriores de base.

Seguimos contando t una sola vez. Con L=log₂3, η=0,976+u, p=(η/L−0,016)/(η−0,016), H₂ la entropía binaria y E=1−η−0,015L+(η−0,016)H₂(p), la cuenta es Θ(2^(Eh)/√h). La estimación es uniforme en el presupuesto entero 0≤bₕ≤r+1 de los **visitantes de B241**, con blanco en u_{K₀} hasta Hᵤ−1. Ese plazo y esa condición se conservan. El presupuesto de los tramos internos de una cadena se define por separado.

## C252 · Contar las fibras por altura y los residuos de continuación

### Los sitios antes del plazo de base

La dificultad es que los bits después de B vienen determinados por los representantes enteros. Como en [Continuación real](CONTINUACION_REAL.md#2-la-continuación-real-del-origen), contamos sitios y acotamos cuántos orígenes pueden producir cada uno. Aquí usamos la altura de los prefijos y la separación aritmética entre los t.

En las palabras conservadas por [C251](PUENTE_DESFASE.md#c251--controlar-la-altura-antes-de-aplicar-la-separación-logarítmica) se tienen los siguientes datos.

- Hasta su plazo de base, cada sitio de X tiene logaritmo binario ≥0,999h y cada sitio de Y o Z lo tiene ≥0,795h.
- En la fecha relativa R, si las dos pendientes iniciales son 2^α·3^β en la variable v, el desnivel J=(βₓ+w_P(x))−(βᵧ+w_Q(y)) es mayor que 0,117h. Aquí se usa el margen estricto 0,117071… de C251, antes de tomar la parte entera.
- El logaritmo binario de X₀ es ≤h+o(h). En efecto para uₜ el peso en Hᵤ es ⌈Hᵤ/L⌉+C₀ con C₀ fijo, y en la prolongación equiprobable el peso adicional es (B−Hᵤ)/2+o(h). El producto de pendientes tiene por tanto logaritmo ≤o(h) y las correcciones de los pasos impares son exponencialmente pequeñas por la altura. Todos los orígenes X se alinean en el mismo sitio.

Como las fechas relativas coinciden, el cálculo por productos da log₂Y₀=log₂X₀−LJ+o(1) para cada pareja. Así log₂Y₀≤0,815h para h grande. El punto que necesitamos mejorar es el **mínimo anterior a Y₀**. Se puede exigir simultáneamente

    min_{0≤i≤Q} Tⁱ(y) ≥ Y₀·2^(−o(h)).                       (1)

Para verlo, volver a la capa de [C250](PLAZO_SESGADO.md#c250--prolongar-con-bits-equiprobables-tras-la-capa-de-peso-fijo). El intervalo libre sesgado comienza treinta pasos después de la alineación y termina en Hᵤ−s, en fechas relativas. Aplicar [B240](RELOJ_SESGADO.md#b240--cobrar-las-estancias-al-cambiar-de-nivel) a partir de **cada inicio determinista** de ese intervalo. Antes de condicionar al peso, dado el prefijo hasta el inicio, mientras no se haya llegado al nivel cero las hipótesis de B240 valen con nivel inicial positivo O(h) y error uniforme en el aditivo. Los bits restantes son independientes de parámetro p. Se usa el control hasta la primera parada y sólo después se restringe a las palabras sin parada de C251. La unión sobre O(h²) inicios y comparaciones cuesta O(h²)·o(h⁻³), aún o(1) al multiplicar por O(√h) para condicionar al peso. Los pesos de X en todos los intervalos de longitud k son pk+o(h) por diferencia de prefijos.

Si Dₖ son las discordancias en uno de estos intervalos, el peso del otro lado es

    pk−(2p−1)Dₖ+o(h) ≤ (1/2 + 0,023(2p−1)/2)k + o(h)
                        ≤ 0,503k + o(h).

Se usó |2Dₖ−k|≤0,023k+o(h). En la prolongación equiprobable, cada paridad del otro lado es también equiprobable dado el pasado porque las dos extensiones alternan su bit. Las diferencias centradas dan k/2+o(h) en todos los intervalos de esa parte, simultáneamente para todas las rutas, con pérdida o(1). No se requiere independencia entre rutas. Al partir un intervalo en los dos tramos sigue valiendo la cota con 0,503.

Como 0,503L<1, desde cualquier inicio de la parte libre hasta la fecha final el logaritmo binario sólo puede aumentar en o(h), usando de nuevo la altura para el error aditivo. Antes de la parte libre basta la altura inicial ≥2^(h−O(1)) y a lo sumo s+30 mitades, frente a log₂Y₀≤0,815h. Esto demuestra (1) sin cambiar el orden de la cuenta.

### Cuántos t por sitio

Fijar el tipo de origen, la ruta, la longitud l hasta su plazo de base y el peso w. Sea a el valor de partida, b=Tˡ(a) y m el mínimo del recorrido hasta b. Para m>l/3 se tiene

    (3m−l)·2ˡb ≤ 3m·3ʷa ≤ 3m·2ˡb.                          (2)

En efecto el cociente 3ʷa/(2ˡb) es el producto sobre las entradas impares t′ de 1−1/(3t′+1). Está entre 1−l/(3m) y 1 por la cota del producto de factores en [0,1]. Esta estimación controla también los extremos de una fibra con un mínimo inferior común.

Para b fijo, los a están en un intervalo de longitud ≤(l/(3m))·2ˡb/3ʷ. El valor a es afín creciente en t y a dividido por su pendiente en t es O(2ʰ) uniformemente, por las fórmulas de los seis orígenes. Por (2), la longitud del intervalo en t es O(h·2ʰ/m). Además dos t admisibles difieren en un múltiplo de 2ˢ·3^(r+4), porque 9t+8 es divisible por 2ˢ y 3^(r+4) divide t. Por tanto por cada b y w hay a lo sumo

    1 + O(h·2^(h−s)·3^(−r−4)/m)                              (3)

índices t. Los O(h) pesos posibles sólo cuestan un factor polinómico.

Para X, m≥2^(0,999h) hace acotada la fibra por peso. Hay a lo sumo 2^(h+o(h)) valores de X₀. Para el otro lado, agrupar b=Y₀ por intervalos [2ʲ,2^(j+1)). Por (1) se puede usar m≥2^(j−o(h)). El producto de 2ʲ por la cota (3) es entonces ≤2^((1−0,016−0,015L)h+o(h)), pues j≤0,815h. Esta compensación entre el número de sitios y su multiplicidad es la razón para estimar el mínimo respecto del propio destino.

### Dos recuentos binarios

Para k≤M cada bloque de 2ᵏ enteros consecutivos recorre una vez todas las palabras de k paridades, por la [biyección de paridades](VISITA_SIETE.md#palabras-con-representantes-reales). En cada intervalo de la cuenta anterior hay espacio para al menos un bloque completo, pues los destinos tienen logaritmo binario ≥0,795h. Cubrir el intervalo entero por bloques y contar después sólo las palabras de interés da una cota superior incluso si muchos destinos no son alcanzables. Si una familia de palabras ocupa una fracción fₖ de los 2ᵏ códigos, el número de t afectados, sumando pesos, intervalos y rutas, es como máximo

    X       fₖ·2^(h+o(h)),
    Y o Z   fₖ·2^((1−0,016−0,015L)h+o(h)).

En relación con 2^(Eh)/√h las pérdidas de exponente antes de aplicar fₖ son

    1−E < 0,0837,
    1−0,016−0,015L−E = (η−0,016)(1−H₂(p)) < 0,0437.

Se usaron E>0,9163 y H₂(p)>0,9545 de [B241](PLAZO_SESGADO.md#b241--ajustar-el-peso-al-nuevo-plazo-y-contar-representantes), con 0,960225·0,0455<0,0437.

**Primera cuenta.** Para N=⌊0,175h⌋, la fracción de palabras con ≤0,0205h impares es ≤2^(−0,0838h+O(1)). Para ≤0,0375h pares es ≤2^(−0,0438h+O(1)). En efecto, para r₀=205 o 375 tomar t₀=r₀/(1750−r₀)<1 y mayorar la fracción de palabras con peso de interés ≤r₀h/10000 por t₀^(−r₀h/10000)·((1+t₀)/2)^N. Las comparaciones exactas para los ahorros c=838 o 438 respectivamente son

    2^(1750−c) · r₀^r₀ · (1750−r₀)^(1750−r₀) > 1750^1750.

Por tanto se excluye una fracción o(1) de los t al exigir A(N)>0,0205h y N−C(N)>0,0375h.

**Segunda cuenta.** Para peso W en k pasos la media de 2^(−W) entre todas las palabras es (3/4)ᵏ. Como log₂(4/3)>0,415, la fracción con W≤0,415k−δh es ≤2^(−δh). Usar δ=0,084 para X y δ=0,044 para Y y Z. Sumar sobre 0≤k≤M todavía elimina sólo o(1) de los t. Quedan simultáneamente

    A(k)>0,415k−0,084h,     C(k)>0,415k−0,044h.                (4)

En particular A(M)>0,24h y C(M)>0,28h para h grande. No hubo que asignar nuevos bits libres ni suponer aleatoriedad en la órbita de un entero ya elegido.

## B243 · Prolongar un encuentro equilibrado y excluir la caída seguida de retorno

**Separación directa.** Supongamos Tⁱ(x)=Tʲ(y) con i≤P+N y j≤Q+N. Las alturas hasta el encuentro son exponenciales, pues desde los plazos de base se pierden a lo sumo N unidades de logaritmo binario. Por la [rigidez de C251](PUENTE_DESFASE.md#rigidez-de-los-dos-relojes), basada en la [cota de Baker y Wüstholz, teorema 5.2.3 en Beukers](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2), deben cumplirse

    i−P=j−Q,     βₓ+wᵢ(x)=βᵧ+wⱼ(y).                            (5)

Desde un sitio común toda prolongación de igual longitud añade el mismo número de impares en ambos lados. Prolongar hasta P+N y Q+N exigiría C(N)−A(N)=J. Pero

    C(N)−A(N) < N−(0,0375+0,0205)h ≤ 0,117h < J.

El argumento sólo necesita contar los bits en la fecha N. Un encuentro físico anterior habría persistido hasta esa fecha, aunque un simple empate de exponentes podría desaparecer.

Así uₜ e yₜ no se reúnen hasta B+N≥⌊1,151h⌋. Incluso al tomar todos los orígenes de X frente a todos los de Y y Z, el menor plazo de base es B−s+6, así que la separación común llega a ⌊1,135h⌋ para h grande. La comparación de Y con Z sigue bajo los plazos de B242.

### Presupuestos de impares con fechas libres

En un presunto encuentro a fechas i,j, poner

    a=A(max(i−P,0)),     b=C(max(j−Q,0)).

Suponer a,b≤1,2h. Entonces i,j=O(h), incluso sin un límite explícito de fechas. En efecto un paso impar desde n≥1 da a lo sumo 2n y un par da n/2. Al cabo de k pasos con w impares desde un sitio t′ el resultado es ≤2^(2w−k)t′ y sigue siendo positivo, de modo que k≤2w+log₂t′. Aplicar esto desde X₀ e Y₀ cuando corresponda.

Para poder usar (5) también aquí, basta verificar que si uno de los dos presupuestos es pequeño, ninguna trayectoria pasa por un sitio ≤2^(0,001h) antes del encuentro. Hay dos casos.

- **Si a≤0,0205h**, la cota de A(N) impide llegar a P+N. Todo el camino de X tiene logaritmo binario al menos (0,999−0,175)h=0,824h. Tras visitar un sitio ≤2^(0,001h), Y o Z sólo podría volver hasta logaritmo binario ≤(0,001+0,585·1,2)h+O(1), estrictamente menor. Para este retorno se usa T(n)+1=(3/2)(n+1) en un paso impar y T(n)+1≤n+1 en un par. Una caída así sólo puede suceder después de Q.
- **Si b≤0,1375h**, la cota de C(M) impide llegar a Q+M. En cualquier prefijo posterior a Q de longitud k y peso w≤0,1375h, por (4) se tiene k<(w+0,044h)/0,415. El logaritmo binario de su último sitio es al menos 0,795h+Lw−k. Como 1,584−1/0,415<0, en todo el camino resulta un coeficiente inferior mayor que

      0,795+1,584·0,1375−(0,1375+0,044)/0,415 = 59703/103750 > 0,575.

  Para que X pase por un sitio ≤2^(0,001h) tendría que avanzar **más de M pasos** después de P, pues 0,999−0,79>0,001. Ya habría pagado más de 0,24h impares por (4). Volver desde allí con los restantes da a lo sumo (0,001+0,585·(1,2−0,24))h+O(1)=0,5626h+O(1) en logaritmo binario. Tampoco alcanza.

En cualquiera de los dos casos se obtienen (5) y una fecha adicional común k=i−P=j−Q. Si k≤N se contradice la separación directa. Si k>N se tiene a≥A(N)>0,0205h y la igualdad de exponentes exige b=a+J>0,1375h. Esto excluye los dos casos. Por tanto en cualquier encuentro con a,b≤1,2h se cumple

    a>0,0205h,        b>0,1375h.                              (6)

No se concluye (5) para todo encuentro de coste ≤1,2h. Sólo se necesitó deducirla bajo la hipótesis adicional de fallo de una de las dos cotas de (6).

## A242 · Transportar los pesos de los contactos al máximo de la cadena

Una cadena empieza en x del grupo X y termina en y de Y o Z. Entre ellos admite cualquier número m de intermediarios positivos z₁,…,zₘ, con repeticiones permitidas. Cada enlace es una igualdad de sitios a fechas independientes. Sean i,j las fechas exteriores en x e y. En el intermediario k, la cadena entra en la fecha lₖ y sale en rₖ. Definir

    pₖ=w_{rₖ}(zₖ)−w_{lₖ}(zₖ),
    F₊=∑max(pₖ,0),      F₋=∑max(−pₖ,0).

Así se cuentan sólo los impares entre los dos contactos de cada intermediario, con multiplicidad si se reutiliza un tramo. El signo se fija al recorrer la cadena de X hacia el otro grupo. Los pares y las fechas anteriores al primero de los dos contactos no se cobran.

**Identidad de pesos.** Como en [A241](PUENTE_DESFASE.md#a241--medir-los-dos-tramos-hasta-el-máximo-de-los-contactos), poner S₀=0, Sₖ=∑_{t=1}^k(rₜ−lₜ), S★=max Sₖ, e=S★, f=S★−Sₘ. El enlace k une dos apariciones de un mismo sitio, al que llamamos bₖ. Desde ese sitio avanzar S★−Sₖ pasos consume Wₖ=w_{S★−Sₖ}(bₖ) impares. Todos llegan al mismo valor y

    T^(i+e)(x)=T^(j+f)(y),      Wₖ₋₁−Wₖ=pₖ.

La segunda igualdad resulta de contar los impares desde zₖ hasta la fecha común lₖ+S★−Sₖ₋₁=rₖ+S★−Sₖ. Elegir cualquier índice de máximo, donde W vale cero. La suma a la izquierda del máximo da W₀≤F₊ y la suma a su derecha Wₘ≤F₋. Además

    F₊−W₀ = F₋−Wₘ ≥ 0.                                        (7)

La cantidad común mide el sobrecoste de sumar tramos cuando hay cambios de dirección. La prueba no usa una cota para m ni necesita que T tenga inversa.

**Aplicación.** Si i≤P y j≤Q, los impares adicionales desde los plazos de base hasta las fechas prolongadas están incluidos en W₀ y Wₘ, respectivamente. Para F₊,F₋≤1,2h se aplica (6). Se obtiene

    F₊>0,0205h,     F₋>0,1375h,     F₊+F₋>0,158h.             (8)

En particular no sirve ninguna cadena con presupuesto r+1 por sentido por muchos pasos pares que se permitan. Si cada aparición de un intermediario tiene un máximo de r+1 impares entre contactos, sin límite global, (8) excluye las cadenas de hasta once apariciones para h grande. En efecto con once, los dos totales estarían por debajo de 1,2h y harían falta al menos dos tramos positivos y diez negativos, ya que (r+1)/h→0,015 y cada tramo aporta en un solo sentido. No se afirma que doce basten.

**Dos intermediarios con fechas locales hasta H.** Con los contactos exteriores dentro de sus plazos de base, [A241](PUENTE_DESFASE.md) obliga a que el máximo sea el enlace central. Por tanto F₊ es exactamente el peso entre los contactos del primer intermediario y F₋ el del segundo. Cada uno es ≤H<1,2h para h grande. Deben pagar por separado las cotas de (8), con independencia del tamaño inicial de esos dos enteros.

**Si todos los contactos exteriores se limitan a H.** Cuando H excede un plazo de base, añadir como máximo max(H−P,0) y max(H−Q,0) a los dos presupuestos antes de aplicar (6). Si todas las rutas usadas por los extremos tienen d≤⌊h/1250⌋, cada corrección es ≤0,000575h+O(1). Para F₊,F₋≤h se siguen exigiendo más de 0,0199h y 0,1369h impares respectivamente, y de nuevo se excluyen once intermediarios de hasta r+1 impares por tramo. Para d hasta s−7 la corrección puede ser mayor. La fórmula con P y Q evita confundir ambos casos.

### Ejemplo del cobro

En la [cadena 14, 9, 19, 29 de A241](PUENTE_DESFASE.md#a241--medir-los-dos-tramos-hasta-el-máximo-de-los-contactos), el primer tramo va de 7 a 11 y consume un impar. El segundo, leído en el sentido de T, va de 44 a 22 y de 22 a 11, sin consumir impares. Así las distancias al máximo son 1 y 2, pero los pesos son 1 y 0. Esta cadena pequeña ilustra (7) y queda fuera de la población asintótica.

## Evidencia y límite

[PesoPuente.lean](PesoPuente.lean) comprueba los dos lados de la estimación de la fibra, generalizando [el suelo fijo anterior](SeparacionDoble.lean). El lema `fibra` usa el peso en vez de la longitud en el factor izquierdo de (2), lo cual da una cota al menos igual de fuerte. Se verifican las comparaciones enteras de los dos recuentos, el transporte de los pesos hasta el máximo, la consecuencia de la sincronía para la separación directa y la exclusión de once tramos bajo la ley de coste de B243. La cota h≥100000 en `doce` y `sinOnce` sólo cubre el redondeo de r. [Versión y axiomas de los catorce enunciados](evidencia_lean_peso_puente.txt).

La estimación por intervalos, el filtrado de los t, las comparaciones logarítmicas y la obtención de la ley de coste son pruebas escritas. Se mantienen las dependencias de la [tabla externa de C249](RELOJ_SESGADO.md#evidencia-y-alcance). No se conoce aquí un umbral operativo de h para el resultado completo.

El [control entero](control_peso_puente.py) enumera para n=0,…,15 los orígenes en [2ⁿ,2^(n+1)), agrupa por destino y peso y contrasta el ancho con el mínimo observado cuando 3m>n. Comprueba los binomiales y la suma ponderada que da (4). En las 65535 trayectorias aparecen 21834 fibras, 11876 de ellas múltiples. Por separado se enumeran los contactos entre orígenes de 1 a 40 con extremos hasta la fecha 1 e intermediarios hasta la 4. En 177790 cadenas de dos intermediarios se verificó (7), con 13014 casos de exceso positivo. La comprobación de la igualdad física usa los iterados originales a ambas fechas prolongadas. [Salida exacta](evidencia_peso_puente.txt).

```sh
python3 -B control_peso_puente.py --bits 15 --origenes 40 --plazo 4
```

Los doce tramos necesarios cuentan **apariciones** en la cadena. La prueba admite repetir un mismo entero. Falta determinar qué se puede ahorrar al compartir un intermediario entre contactos de varias rutas, y si las restricciones aritméticas de los índices permiten siquiera alcanzar ambos presupuestos. La reunión sin restricciones sigue abierta.
