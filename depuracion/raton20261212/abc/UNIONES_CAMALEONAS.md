# Camaleonas · Dos tramos unidos por abc

[Camaleonas](../CAMALEONAS.md) · [Balance de altura](../cadenas/ENTRADAS_CAMALEONAS.md) · [Verificación local de abc](VERIFICACION_ABC.md) · [Enunciados y axiomas](axiomas_uniones.txt)

**Para todo δ>0 hay una constante K≥1 que sirve para dos imitaciones cualesquiera, aunque se cambie de fantasma y se elijan las referencias después de mirar la trayectoria.** Si se copian n entradas de −a y luego m de −b, y −f es donde habría terminado la primera referencia,

    2^((1−δ)(n+m)) ≤ K (x+a) máx(1, |b−f|).                          (1)

El cambio se mide en el corte. Las referencias pueden ser enteros no positivos sin periodicidad conocida. La [prueba de (1) en Lean](DosTramosVerificados.lean) usa la forma clásica de [abc para enteros positivos](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Basic.lean#L12-L19) compilada en la revisión indicada. La declaración `dos_fantasmas` ya no recibe ningún resultado diofántico como argumento. No da un valor de K. Corresponde al caso de dos tramos del [producto de los cambios](../PRECIO_DE_LAS_IMITACIONES.md) y admite también huecos y períodos locales.

Para las quince fases, al agrupar por parejas obtenemos una desigualdad finita para **cualquier número de tramos**. Su consecuencia escrita, para un origen fijo, es un límite inferior de 4,342532… en el cociente entre número de tramos y ln de la longitud. Se conserva la [cota explícita anterior](../cadenas/CADENAS_CAMALEONAS.md). Con Evertse por escrito se conoce [crecimiento superlogarítmico](../cadenas/GRUPOS_CAMALEONAS.md), que es más fuerte en el límite.

## Reloj y aritmética de la unión

T divide por dos si el entero es par y toma (3y+1)/2 si es impar, también en enteros negativos. El origen x es positivo y x_t=T^t(x), sin detenerse en 1. Se leen las paridades de las entradas en [0,N). Escribimos P(w) para el número de impares en una palabra binaria w de longitud l. Su término aditivo C(w) satisface

    2^l x_{t+l} = 3^P(w) x_t + C(w),
    C(w) = ∑_{i impar en w} 2^i 3^(número de impares posteriores a i),
    0 ≤ C(w) ≤ 2^(l−P(w)) 3^P(w) ≤ 3^l.

Los índices empiezan en cero. La fórmula se comprueba por composición, y [AfinUnion](AfinUnion.lean) verifica la cota por inducción. En un hueco de longitud g y p impares escribimos F=2^(g−p) 3^p. Tanto 2^g como 3^p y el término aditivo del hueco están acotados por F.

**Lema aritmético.** Sean U=3^i u, V=2^L v con u,v enteros no nulos, c=|V−U| y N=n+L. Si 0≤i≤N, para todo δ>0 tenemos

    2^((1−δ)N) ≤ K 2^n |u| máx(1,c).                               (2)

La constante sólo depende de δ. El lema se prueba en [ReducirUnion](ReducirUnion.lean), [PrecioUnion](PrecioUnion.lean), [EscalaUnion](EscalaUnion.lean) y [PotenciaUnion](PotenciaUnion.lean).

Si c=0, 2^L divide u. Si c>0, sean d=mcd(|U|,|V|), A=|U|/d, B=|V|/d, C=c/d. Uno de A,B,C es suma de los otros dos. Todos son positivos y coprimos dos a dos. Cada primo de ABC divide 6|uv|C. Por ello su radical R es a lo sumo 6|uv|c/d. Sea M la constante de abc para ε=δ/16. Como la suma de la terna es al menos B, en las tres orientaciones se obtiene

    2^L |v|/d = B ≤ M R R^ε,
    2^L ≤ 6 M |u| c (6|uv|c)^ε.

El divisor común se cancela incluso si tiene factores 2 o 3. Si 2^n |u| máx(1,c)≥2^N basta K≥1. En el caso restante N≥1, y con Y=2^N tenemos |u|,c≤Y, 3^i≤Y², |v|≤3^i |u|+c≤Y⁴ y 6≤Y³. En particular 6|uv|c≤Y^16. Tomando K=máx(1,6M) resulta (2).

## Referencias arbitrarias y un hueco

Se observan n entradas que imitan a −a, g libres y m que imitan a −b. Se permiten longitudes cero. Sean N=n+g+m, q los impares de la primera pieza y p los del hueco. La función `referencia` da f=−T^n(−a). Al restar las dos órbitas durante cada imitación se obtienen enteros positivos u,v con

    x+a=2^n u,       x_n+f=3^q u,       x_{n+g}+b=2^m v.

La igualdad exacta es

    2^(g+m) v − 3^(q+p) u = C(hueco) + 2^g b − 3^p f = J.

El [lema de las referencias](NegativasUnion.lean) y la declaración `dos_referencias` prueban

    2^((1−δ)N) ≤ K (x+a) máx(1, |J|).                               (3)

Con g=0 se obtiene (1). Si a,b,f≤G, el lado derecho de (3) se puede acotar por K(x+G)(1+2G)F. Dividiendo por 2^g,

    2^(n+m−δN) ≤ K (x+G)(1+2G) (3/2)^p.                              (4)

En particular, con G fijo, N→∞ y log₂(x+1)=o(N), se exige n+m≤(log₂(3/2))p+o(N), luego liminf g/N≥log₃ 2. Si g/N→log₃ 2, se sigue p/g→1. Se aplica (4) primero con δ fijo y después se hace δ arbitrariamente pequeño. Esta consecuencia no presupone que los sitios del hueco sean errores.

## Dos períodos elegidos localmente

La primera palabra de longitud n=h+r tiene período h≥1 si las primeras r entradas coinciden con las que se obtienen al desplazarlas h posiciones. Puede haber una copia final incompleta. Se exige x_h≠x, incluso si r=0. Para un ciclo mínimo esta condición se cumple para cualquier desplazamiento propio. Sea q el peso del primer período, d=3^q−2^h, C₀ el término aditivo de ese período y C₁ el de las **últimas** h entradas. El peso completo es Q. Al restar los trayectos, con coprimalidad de 2 y 3, se obtiene un entero k distinto de cero, posiblemente negativo,

    x_h − x = 2^r k,
    d x + C₀ = 2^n k,         d x_n + C₁ = 3^Q k.                    (5)

En efecto, tras las r comparaciones x_n−x_r=3^P k, donde P cuenta los impares de las primeras r entradas. Las últimas h entradas tienen el mismo peso q que las primeras h, luego 2^h x_n−3^q x_r=C₁ y Q=P+q. Véase [CocienteUnion](CocienteUnion.lean).

La segunda palabra empieza en x_{n+g}, tiene longitud m=j+s, período j≥1 y comparación inicial entre valores distintos. Sean e su pendiente análoga, C₂ el término aditivo de sus primeras j entradas y l su cociente. Quitamos el extremo común después de transportar por el hueco. Con H=h+j se tiene

    2^(g+m) d l − 3^(Q+p) e k = d e C(hueco) + 2^g d C₂ − 3^p e C₁ = D,
    |D| ≤ 3·3^H F,             2^n |e k| ≤ 3^H (x+1).

Las pendientes son impares no nulas y su valor absoluto no excede 3 elevado al período. Así (2) se aplica con u=e k y v=d l, incluidos los cambios de signo. [EnlaceUnion](EnlaceUnion.lean) verifica la identidad y las cotas. [DosTramosABC](DosTramosABC.lean) deduce las dos formas cerradas en `dos_con_enlace` y `dos_periodos`, con N=n+g+m,

    2^((1−δ)N) ≤ K 3^H (x+1) máx(1, |D|),                             (6)
    2^(n+m−δN) ≤ 3K 3^(2H) (x+1) (3/2)^p.                             (7)

Si D=0 se puede eliminar K y δ en (6) porque 2^(g+m) divide e k. Si H=o(N), log₂(x+1)=o(N) y N crece, el argumento de (4) vuelve a exigir liminf g/N≥log₃ 2. Con g=0 y H=o(N), se exige liminf log₂(x+1)/N≥1. El coeficiente de H en el logaritmo de (7) es explícito e independiente de δ. La [estimación para varios intervalos](../cadenas/HUECOS_CAMALEONAS.md#el-enunciado-local) sigue dependiendo de Schlickewei por escrito.

## Qué fijan el pasado y el futuro de una pieza

Tomamos ahora una sola pieza de longitud n=h+r que comienza en el tiempo t de una lectura desde x. El cociente es k=(x_{t+h}−x_t)/2^r. Escribamos P y C para el peso y el término aditivo de las t entradas anteriores. Con la misma notación local de (5),

    2^(t+n) k = 3^P d x + d C + 2^t C₀.
    2^(t+n) k ≡ d C + 2^t C₀       módulo M=3^P |d|.                   (8)

El módulo es impar. El [cálculo en Lean](ClasesUnion.lean) verifica la identidad y que, al sustituir x por x+2^(t+n) z con z natural, se conservan las paridades hasta t+n y k pasa a k+3^P d z. A la inversa, dos orígenes ordenados con esas paridades difieren en un múltiplo de 2^(t+n). Así el menor representante positivo del prefijo genera la progresión entera hacia adelante. Se excluye k=0 si se pide que la pieza sea abierta.

Si se añaden f paridades después de la pieza, éstas determinan una clase `y` para x_{t+n} módulo 2^f. Por (5),

    3^Q k ≡ d y + C₁                 módulo 2^f.                      (9)

En particular el módulo conjunto es M·2^f. Entre z=0,…,2^f−1 aparecen todas las clases compatibles con (8), exactamente una vez cada una. En efecto, 3^P d es impar. Por (9) también se recorren las 2^f clases de y, correspondientes a las 2^f palabras futuras por la caracterización de prefijos. Para esta biyección se permiten los retornos. Excluir un representante con k=0 no impide obtener la misma continuación con z mayor.

Para un umbral entero L≥0 el número de continuaciones que admiten 0<|k|≤L es a lo sumo mín(2^f,1+⌊2L/M⌋), contando los enteros de una progresión en [−L,L]. Es un conteo de palabras posibles, sin asignar probabilidades a una órbita concreta. Si la clase final es v entre cero y M·2^f−1, se tiene |k|≥mín(v,M·2^f−v) cuando v>0, y |k|≥M·2^f cuando v=0 y k≠0. Para r>0 el mayor valor en las posiciones t y t+h, situado en u, tiene z_u≥r+log₂|k|. Así se puede conservar la suma de 2r w_u² log₂|k| en el lado izquierdo del balance (2) usando el [saldo de la altura de entrada](../cadenas/ENTRADAS_CAMALEONAS.md#siguiente-problema). La deducción para el futuro y el conteo son escritos.

**Ejemplo.** En el prefijo 110111 tomamos t=3, h=1, r=2. Entonces d=1, P=2, C=5, C₀=C₁=1 y Q=3. Los orígenes positivos son 27+64z y k=4+9z. El primer bit después de la pieza da k≡4 módulo 18 si es impar, y k≡13 si es par.

| Origen | x₃ | x₄ | k | x₆ | Dos paridades siguientes |
|---:|---:|---:|---:|---:|:---:|
| 27 | 31 | 47 | 4 | 107 | 11 |
| 91 | 103 | 155 | 13 | 350 | 01 |
| 155 | 175 | 263 | 22 | 593 | 10 |
| 219 | 247 | 371 | 31 | 836 | 00 |

## Cadenas de longitud arbitraria

Si cada referencia de comienzo y final tiene magnitud ≤G, se puede tomar A=ln(K(G+1)²) en la estimación por parejas. Fijemos 0<δ<1 y pongamos

    b = ln(3/2),       a = (1−δ) ln 2,       R = 1+b/a.

Desde un valor y, una pareja de longitud L exige aL≤A+ln(y+1) por (1). El tramo que queda solo admite una segunda pieza vacía. Como T(y)+1≤(3/2)(y+1), a la salida la cantidad A+ln(y+1) aumenta a lo sumo bL. Para una cadena de m piezas y N entradas, agrupando así,

    b N ≤ (R^⌈m/2⌉−1) (A+ln(x+1)).                                  (10)

La inducción usa el presupuesto de la cola incrementado en bL, pues la órbita puede bajar. Es decir, si la cola con k parejas satisface b N'≤(R^k−1)H' y H'≤H+bL, entonces b(L+N')≤R^k(H+bL)−H≤(R^(k+1)−1)H.

[ParejasUnion](ParejasUnion.lean), [CadenaUnion](CadenaUnion.lean) y [FasesUnion](FasesUnion.lean) llevan la prueba hasta `quince_fases` con G=136. Se verifica la clausura de las quince fases bajo el mapa negativo y se utiliza la noción original de lista válida de imitaciones. Para x fijo y N→∞, despejar m, dividir por ln N y hacer δ→0 después del límite inferior da

    liminf m/ln N ≥ 2 / ln(log₂ 3) = 4,342532462… .

Esta última inversión es escrita. No se obtiene una tasa lineal ni un control de todas las mezclas de paridades.

## Evidencia y alcance

Desde esta carpeta se ejecuta el control entero con

    python3 -I control_uniones.py --longitud 10 --prefijo 9 --futuro 4 --referencias 31

El [programa](control_uniones.py) recorre los orígenes de 1 a 1024 durante diez pasos. En las [120880 uniones de patrones periódicos](evidencia_uniones.txt) aparecen las cuatro combinaciones de signos, 1218 uniones con D=0 y 101098 con D≠0 y divisor común mayor que uno. Del total, 16896 tienen comparación efectiva en ambas piezas. Se ensayaron además las 16 continuaciones en 3496 familias de prefijos y piezas de nueve entradas en conjunto. Se descartó el retorno del representante inicial. Con referencias entre −31 y 0 se cotejaron 531456 ternas, 512772 con alguna referencia ajena a las quince fases. Para esas referencias se eligieron huecos vacíos y huecos máximos que dejan una entrada al final. El programa compara el recorrido con los términos aditivos construidos por posiciones y verifica el soporte primo tras dividir por el mcd. Tardó 3,05 s con 13280 KiB. No estima K.

Para Lean se utiliza la [instalación aislada de abc](VERIFICACION_ABC.md#reproducción) de la revisión 0a7d702. Con la misma carpeta de trabajo ya preparada se ejecuta

    python3 -B comprobar_uniones.py --trabajo "$trabajo" --repetir

El [verificador](comprobar_uniones.py) contrasta las fuentes de los 507 módulos de OpenAI con sus objetos Git y reutiliza sus archivos compilados y la caché de Mathlib. Genera los objetos locales desde una carpeta temporal vacía, con Lean 4.34.1. Extrae las declaraciones necesarias de CambiosFantasma, PrecioFantasma y CuentaCamaleonas sin cargar las tablas del resto del Ratón. Actualiza dos nombres obsoletos de lemas en la prueba de bloque, conservando su enunciado. Se recompilan catorce módulos nuevos y nueve auxiliares, con [46 consultas de axiomas](axiomas_uniones.txt). Las cinco declaraciones finales dependen sólo de propext, Classical.choice y Quot.sound. La ejecución con la segunda revisión de los catorce módulos nuevos y tres auxiliares mediante `leanchecker` a un hilo tardó 134,29 s y alcanzó 4209728 KiB de máximo residente por proceso. Ambas comprobaciones emplean el núcleo de Lean. No se repitió la compilación de los 507 módulos externos.

## Siguiente pregunta

Para tres piezas consecutivas hay dos uniones. El cociente central aparece a la derecha de la primera y a la izquierda de la segunda. Estudiar cuánto obliga la compatibilidad simultánea de sus clases módulo potencias de dos y de tres. Multiplicar dos cotas por parejas sin descontar la pieza compartida no establece la cota del producto para tres referencias.
