# Un candidato calculado sin invertir el árbol

18 de diciembre de 2026 · [Adelanto mínimo de cada padre](ADELANTO_IMPAR.md) · [Censo y fórmulas](FORMULAS_CUATRO.md) · [Paso ternario](../PASO_TERNARIO.md) · [Axiomas](evidencia/axiomas_cuatro.txt)

## C · La regla sobre todos los positivos

Sea T(x)=x/2 para el par y (3x+1)/2 para el impar. Se sigue después de 1. Para n≥1 y h natural, y=Tʰn y w=w(h,n) cuentan respectivamente el sitio y las entradas impares en los h pasos desde n. Definir

    Rᵈ(n,h) ⇔ ∃ m,j, 0<m<n, j≥0, Tʲm=y, w(j,m)≤w+d.

Es una pregunta de orden entre enteros. El reloj j está libre. La condición adicional de pendiente que figura en F_d de [Paso ternario](../PASO_TERNARIO.md) se omite. Al aumentar h se conserva cada Rᵈ por continuación común.

**Teorema.** En cada una de las dos filas, para todos los n y h del intervalo, R⁴(n,h) equivale a R²(n,h) o al éxito del único candidato indicado.

| Plazo del origen | Candidato m |
|---|---|
| 0≤h≤32 | 8⌊(8n+45)/81⌋−1 |
| 0≤h≤62 | 8⌊2^(h+4)(y+1)/(18·3^(w+2))⌋−1 |

Éxito significa 0<m<n, T^(h+6)m=y y w(h+6,m)=w+4. Si el piso es cero se rechaza. En la primera fila se puede elegir m **antes de mirar la órbita**. El teorema permite decidir qué añade el cupo cuatro respecto de dos. Puede haber otros visitantes si se admiten más impares o si ya se tenía R².

Para el padre piloto se llega más lejos,

    R⁴(212383+589824t,h)  ⇔  R²(212383+589824t,h) o t≡4 mod 9,       (1)
    para t≥0 entero y 0≤h≤116.

La forma inicial de esta regla se verifica en [los primeros 16 pasos](ADELANTO_IMPAR.md). El nuevo tramo cubre las 2¹⁰⁰ extensiones binarias desde el paso 16 sin recorrerlas una a una. El [contraste de 248743](FORMULAS_CUATRO.md) explica por qué (1) requiere tener en cuenta el padre.

## B · La comparación de recorridos

Primero suponer 100(w+1)≤n y R⁴ sin R². Cada sitio del origen hasta h es ≥n. En caso contrario se podría avanzar desde el sitio menor. En cualquier trayectoria que llegue a y con ≤w+2 impares, cada sitio es también ≥n por la misma razón.

En una ruta de longitud j desde x, peso r y todos los sitios ≥n con x+r≤3n se tiene

    3ʳ x ≤ 2ʲ Tʲx ≤ 3ʳ(x+r).                                       (2)

La primera desigualdad sólo necesita el término aditivo no negativo. Para la segunda, en un prefijo de largo i y peso v ya acotado por 3ᵛ(x+v), se cumple 2ⁱ n≤3ᵛ(x+v)≤3^(v+1)n. La salida impar multiplica el numerador por tres y suma 2ⁱ, que cabe en el incremento de v. La salida par no cambia el numerador.

Tomar un visitante que realiza R⁴. Se pueden quitar mitades iniciales. Si después del primer impar sólo restasen w+2 impares, su salida u sería ≤3n/2. Para ver la contradicción, comparar cualquier u con 4u≤9n que llega a y con peso w+2 y reloj j. Aplicar (2) en ambas rutas da

    9n ≤ 2^(j−h)(n+w),       2^(j−h)n ≤ 9(u+w+2).

Se deduce 2^(j−h)>8 y <32, luego j=h+4 y 2u>3n. Por tanto el visitante consume w+4 impares. Si tras el primero hay una mitad, se ha llegado a un menor con un reloj más corto y se puede reiniciar la prueba allí. Con dos impares iniciales consecutivos se llega a

    u+1=9(m+1)/4,   T^(h+4)u=y,   w(h+4,u)=w+2.                      (3)

El recorrido desde u está sobre el piso n. La prueba por inducción en el reloj del visitante está en [CuatroImpares](lean/CuatroImpares.lean).

### La suma que controla el desplazamiento

En un recorrido desde x de j pasos, llamar vᵢ al peso antes de salir del sitio i y definir

    D(x,j) = Σ 2ⁱ/3^vᵢ   sobre 0≤i<j con Tⁱx par.
    2ʲ(Tʲx+1)/3^vⱼ = x+1+D(x,j).                                     (4)

En la coordenada x+1 los impares son multiplicaciones exactas por 3/2. Una mitad añade 1/2 al valor que daría multiplicar por 1/2, lo cual da el sumando de (4). Aplicando la parte inferior de (2) a la cola que parte del sitio i y la superior al origen n se obtiene

    100 A·2ⁱ ≤ 101 B·3^vᵢ,
    (A,B)=(1,1) desde n,      (A,B)=(9,16) desde u.                   (5)

En particular u debe ser impar, pues en su primer paso una mitad violaría (5). Así u+1=18k y m=8k−1. La pendiente de m respecto de n al fijar ambas palabras es 64/81.

Para acotar D se registra e=i−vᵢ, el número de pares ya usados. Si la próxima salida es par, el mayor posible 2ⁱ/3^vᵢ se obtiene con el menor v tal que

    100 A·2^(v+e+1) ≤ 101 B·3^v.

En efecto 2ⁱ/3^vᵢ=2ᵉ(2/3)^vᵢ. Se redondea cada incremento de (A/B)D **hacia arriba** en milésimas. [CuentaPares](lean/CuentaPares.lean) y [RedondeoCuatro](lean/RedondeoCuatro.lean) comprueban las desigualdades de incremento en todos los pares posibles (i,vᵢ), sin depender de que el redondeo sea óptimo. Se obtienen las siguientes cotas.

| Plazo h | D(n,h) | 9 D(u,h+4) |
|---|---:|---:|
| ≤32 | ≤4,581 | ≤87,296 |
| ≤62 | | ≤160,160 |

Por (4),

    2^(h+4)(y+1)/3^(w+2) = 18k + D(u,h+4).

El error es inferior a 18. Esto da el segundo piso del teorema. Por otra parte

    9u−16n = 162k−16n−9 = 7+16 D(n,h)−9 D(u,h+4).                     (6)

Para h≤32 la última expresión está estrictamente entre −81 y 81. Despejando k se obtiene el primer piso. El módulo 81 proviene de cuatro entradas impares y el paso ocho entre candidatos de los tres impares iniciales.

### Aplicación especial al piloto

Para h≥16 se conocen los primeros cinco sumandos de D(n,h) en el piloto. Su suma es 37216/59049≤0,631. Al usar este dato para iniciar la cuenta, hasta h=116 se tiene

    D(n,h)≤15,951,       9 D(u,h+4)≤292,384.

Poner U=(16n−7)/9=377569+2²⁰t. Por (6) se obtiene U−30≤u≤U+29. Al probar los primeros 20 pasos de cada uno de los 60 desplazamientos, todos salvo −18 y 0 presentan un sitio menor que n. Basta un sitio con valor inicial <212383 y pendiente ≤589824 en t. Ambos desplazamientos restantes dan u+1≡0 mod 9 sólo para t≡4 mod 9.

En sentido directo, T⁶(2031943+2²²v)=212383+589824(4+9v) con peso cuatro. Para h<16 una visita se prolonga hasta 16, donde la inversión exhaustiva ya da el resto necesario. [DesplazaCuatro.ciento_dieciseis](lean/DesplazaCuatro.lean) certifica las dos direcciones de (1).

## A · Entrada pequeña y controles

Para suprimir 100(w+1)≤n en los dos pisos basta tratar 1≤n<6300. La prueba [InicialCuatro](lean/InicialCuatro.lean) usa una ficha para cada 2≤n≤6299. En n=1 no hay un positivo menor. La ficha usa dos fechas i≤s. Desde s sirve un testigo de R², o se pone s=63 fuera del plazo. Antes de i se verifica una de dos condiciones en i−1, la cota de tamaño o la imposibilidad de R⁴ por inversión. Las dos retroceden a las fechas anteriores. De i hasta s−1 se comprueban directamente los candidatos de ambas fórmulas cuando corresponden. No se necesita que s sea la primera fecha.

El [generador](control/fichas_cuatro.py) busca testigos avanzando desde cada menor, y el núcleo comprueba cada ficha y la igualdad con el intervalo de enteros. Los teoremas Iniciales.por_origen e Iniciales.por_sitio se generan y se comprueban con `bash comprobar.sh cuatro`. El programa [cuatro.py](control/cuatro.py) reconstruye además las cotas del piloto por fracciones y revisa los desplazamientos. Las fechas 32, 62 y 116 son límites certificados. No se afirma que sean óptimos. Los dos ensayos todavía permiten supervivientes y no se retira ningún padre.
