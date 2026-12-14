# Camaleonas · Dos discrepancias y tres tramos de coincidencia

[Camaleonas](../CAMALEONAS.md) · [Plazo para dos recorridos](PlazoDoble.lean) · [Media vuelta](VentanasDobles.lean) · [Todos los giros](OrdenDoble.lean) · [Reproducción](comprobar_moviles.sh)

**Dos enteros de hasta B bits que siguen distintos a los N pasos y discrepan s veces en paridad satisfacen**

    N+P ≤ 2P (7/5)^s,       P=12(B+2)+⌊log₂ K⌋+17.             (1)

La base baja de [log₂ 3](PlazoExacto.lean) a 1,4. K es una constante absoluta del [teorema 2 de Evertse, p. 228, (14)](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5). Su valor no se calcula. Para un par fijo que nunca se reúne resulta s≥ln N/ln(7/5)−O(1). También se permiten dos orígenes distintos que no pertenezcan a una misma órbita.

En un ciclo positivo de período mínimo n que evita el 1, todo giro propio de orden al menos A, con A≥2 fijo, satisface

    s ≥ A ln n/ln(7/5) − A ln ln n/ln(7/5) − O_A(1).             (2)

Aquí se añade la [premisa de Rhin](../ciclos/GIROS_CAMALEONAS.md#mapa-índices-y-premisas). Escribiendo L=ln n/ln(log₂ 3), los coeficientes de L en (2) se muestran con seis decimales truncados. Los errores de orden ln L siguen presentes.

| Giros incluidos | A | [Cota anterior por orden](ORDEN_EXACTO_CAMALEONAS.md) | Con tres tramos |
|---|---:|---:|---:|
| Todos los propios, incluida la media vuelta | 2 | 2 | 2,737585… |
| Todos salvo la media vuelta | 3 | 3 | 4,106378… |
| Salvo media vuelta y ambos tercios | 4 | 4 | 5,475170… |

La inversión asintótica y la lectura de los coeficientes son escritas. Lean comprueba (1) y las desigualdades finitas para ciclos bajo las premisas detalladas abajo. Los límites [102 para cualquier giro](../ciclos/AJUSTE_CAMALEONAS.md) y [164 en media vuelta](../ciclos/MEDIA_CAMALEONAS.md) conservan su utilidad al no conocer K.

## Qué se compara

Se usa T(x)=x/2 en pares y (3x+1)/2 en impares. Sean 0<x,y<2^B enteros, xᵢ=Tⁱ(x), yᵢ=Tⁱ(y). No se detiene la iteración al llegar al 1. Se compara la paridad en los índices 0,…,N−1 y se exige x_N≠y_N. Una reunión anterior también daría igualdad al final. Todo es determinista y cada paso se cuenta en el reloj del atajo.

Leemos a coincidencias, una discrepancia, b coincidencias, otra discrepancia y c coincidencias. Los tres tramos pueden ser vacíos. El último puede terminar antes de la próxima discrepancia. Sean p y q los pesos en impares de los tramos de longitudes a y b. Si las paridades coinciden l veces, la diferencia se multiplica por 3^peso/2^l. En particular 2^l divide a la diferencia inicial. Si el siguiente sitio es una discrepancia, el cociente por 2^l es impar. Esto se prueba en [TramoDoble](TramoDoble.lean).

## Eliminar los valores en las dos discrepancias

Intercambiamos los recorridos si hace falta para que en la primera discrepancia X=xₐ sea impar e Y=yₐ sea par. Sean X′=T(X), Y′=T(Y). Por la divisibilidad anterior tenemos

    x−y=2^a u,         X−Y=3^p u,          X′−Y′=2^b v,

con u y v impares. En la segunda discrepancia los valores U,V tienen el mismo resto afín z,

    2^b U=3^q X′+z,    2^b V=3^q Y′+z,     0≤z≤3^b−2^b.

Pongamos D=T(U)−T(V). Se tiene D≠0 y 2^c divide a D. Definimos

    W = 4z+2^(b+1)−3^q,       Z = W−3^(p+q+1)u.

W es impar y |W|≤7·3^b. [La identidad de las dos discrepancias](DosDiscrepancias.lean) distingue dos orientaciones.

    2^(b+2) D = Z + 2^b 3^q·8v       si U es impar,
   −2^(b+2) D = Z                    si V es impar.             (3)

Para verla basta usar 2X=2(X′−Y′)−(X−Y)−1. Si U es impar aparece 9X+3−Y=8(X′−Y′)−3(X−Y)−1. Si V es impar aparece 3Y−3X−1 después de cambiar el signo. Así, en (3) se cobran los cocientes u,v y el resto del tramo central. Los valores enteros de entrada sólo intervienen a través de esos cocientes.

**Caso de cancelación.** Cuando Z=0, la segunda línea implicaría reunión. En la primera D=2·3^q v tiene exactamente un factor 2. Luego c≤1, con una coincidencia si se sigue leyendo hasta la próxima discrepancia. Por ejemplo,

| Entrada | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Desde 7 | 7 | 11 | 17 | 26 | 13 | 20 | 10 |
| Desde 6 | 6 | 3 | 5 | 8 | 4 | 2 | 1 |

Las discrepancias caen en 0, 4 y 6. Con a=0, b=3, p=0, q=2, z=5, u=v=1 se obtiene W=27, Z=0 y D=18. El [lema de cancelación](SumaDoble.lean) excluye Z=0 cuando se exigen al menos dos coincidencias al final.

## Cuánto puede medir el tercer tramo

Tomamos R=3 y r=60000 en la [especialización entera de Evertse](../PRECIO_DE_LAS_IMITACIONES.md#el-único-insumo-diofántico). Su declaración es `Estimacion 3 60000 K`. La existencia de K≥1 se justifica por escrito. El exponente 1/r y los redondeos se eligen para obtener una recurrencia de base 7/5. No se afirma que sean óptimos.

Definimos e(t)=⌈293t/500⌉. De 3^41≤2^65 se sigue 3^t≤2^(t+e(t)). También 2^t(xₜ+1)≤3^t(x+1), por lo que la salida de t pasos cabe en B+e(t) bits. Usamos C=B+e(a+1). Se tiene a<B y b<C, pues una discrepancia después de tantas coincidencias exigiría dos enteros distintos congruentes módulo una potencia de dos mayor que ambos.

Para c≥2 se toman los tres términos W, −3^(p+q+1)u, 2^b 3^q f de (3), con f=8v o f=0. El primer término y los dos primeros sumados son no nulos, y 2^b divide al segundo prefijo. El total es múltiplo no nulo de 2^(b+c). [TresTramos](TresTramos.lean) construye esta cadena con ambas orientaciones. Quitando las potencias señaladas, el producto de los máximos entre 1 y el valor absoluto de cada coeficiente es ≤2^w, con

    w = b+e(b)+3 + (B−a) + 3+(C−b).

En efecto, |u|≤2^(B−a), |v|≤2^(C−b) y |W|≤7·3^b. Tanto w como los exponentes de los tres términos están acotados por J=10(B+1). Cada sumando tiene magnitud ≤12^J. Aplicando [propagar](../CadenaDeCortes.lean) y 12^J≤2^(4J), [BitsDobles](BitsDobles.lean) da

    r(b+c) ≤ 3(⌊log₂ K⌋+1+40(B+1)) + r w.

Al sustituir C y redondear, el [límite local](LimiteDoble.lean) queda

    500c + 207(a+b) ≤ 1001 B + 500(⌊log₂ K⌋+10).               (4)

Para c≤1 se obtiene directamente de a<B y b<C. Esta desigualdad permite que cualquier tramo agote su propio ancho. Lo que restringe es hacerlo tres veces seguidas.

## Recurrencia sobre prefijos que se solapan

Si hay s+3 discrepancias, sea p el índice de la primera de las tres últimas, ahora sin relación con el peso usado en (3). Desde p+1 se leen los tres tramos anteriores. El índice de la última discrepancia es t=p+1+a+1+b y N=t+1+c. Los prefijos de longitud p y t tienen s y s+2 discrepancias respectivamente. [UltimosCortes](UltimosCortes.lean) comprueba esos índices incluso con discrepancias consecutivas.

Sustituyendo B+e(p+1) en (4) se obtiene

    500 N ≤ 795 p + 293 t + 1001 B + 500(⌊log₂ K⌋+17).

Para P de (1), 588P absorbe los dos términos independientes de p y t. Se tiene entonces 500(N+P)≤795(p+P)+293(t+P). La inducción cierra con λ=7/5 porque 795+293λ²≤500λ³. El caso de hasta dos discrepancias usa el [plazo anterior](PlazoExacto.lean). La inducción completa está en [PlazoDoble](PlazoDoble.lean).

## De la media vuelta a todos los giros

En un ciclo de período mínimo n con 0<h<n, se compara una vuelta completa desde x y Tʰ(x). Llamamos s a la distancia de Hamming y S a cualquier entero ≥máx(82,s). El orden del giro es el menor u≥1 con n divisor de uh. Usamos el mismo K y la forma homogénea [CotaRhin](../ciclos/OchentaDos.lean) para limitar el mínimo por n^15 y obtener ⌊log₂ n⌋+1≤S.

Cuando n=2h, [media](VentanasDobles.lean) da directamente

    h ≤ 2 P(17S,K) λ^⌊S/2⌋,       P(B,K)=12(B+2)+⌊log₂ K⌋+17.

Las dos mitades aportan el mismo número de discrepancias. El retorno exacto después de dos giros permite tomar las dos ventanas completas, y la prueba no exige que un múltiplo del giro produzca un desplazamiento pequeño no nulo. Aquí bastan Evertse hasta tres términos y Rhin.

Para el caso general fijamos A≥2 y suponemos que el orden es al menos A. [OrdenDoble](OrdenDoble.lean) prueba

    n ≤ C S λ^⌊S/A⌋,                                              (5)

donde C depende de A y de las constantes aritméticas. La prueba distingue dos casos.

1. Si algún t<2A positivo da retorno, hay A ventanas disjuntas de longitud ⌊n/t⌋ desde los primeros A múltiplos del giro. En efecto, para 0<u<A, v=uh mod n es positivo y t v y t(n−v) son múltiplos positivos de n. Alguna ventana aporta a lo sumo ⌊S/A⌋ discrepancias. Empezando la cadena de ventanas en el mínimo y usando el [cociente entre fases](../ciclos/OrdenGiro.lean), los valores que se comparan caben en (15+A)S bits. [RetornoDoble](RetornoDoble.lean) aplica (1) con C=2A(2P(15+A,K)+1).
2. Para orden ≥2A se usa la [cota anterior](ORDEN_EXACTO_CAMALEONAS.md#enunciado) con 2A. Se recibe además `Estimacion R (8R) J` con R=3(2A)². Para k=⌊S/(2A)⌋ se cumple S≤2A(k+1), k+1≤5(6/5)^k y (6/5)log₂ 3≤λ². [EscalaDoble](EscalaDoble.lean) absorbe un factor S y permite tomar C igual a 10A veces la constante anterior de orden 2A.

Se toma el máximo de ambas constantes. Para A=2, [todos](OrdenDoble.lean) utiliza las estimaciones de 3 y 48 términos y Rhin. No requiere la verificación de Bařina.

Tomando S=máx(82,s) en (5), el crecimiento de n obliga a S=s desde cierto n. Si s≥A ln n/ln λ ya basta. En caso contrario ln s≤ln ln n+O_A(1). Al tomar logaritmos en (5) resulta (2). En particular, para c fijo, s≤cL exige desde cierto período que el orden sea a lo sumo ⌊c ln λ/ln(log₂ 3)⌋, aplicando (2) con el siguiente entero o con 2 si éste es menor. Por ejemplo, con c=4 sólo podría quedar la media vuelta.

## Alcance y reproducción

Para dos recorridos arbitrarios, la [prueba posterior por subespacios](SUBESPACIOS_CAMALEONAS.md) supera todos los múltiplos de ln(N/B) cuando N/B tiende a infinito. La estimación [por grupos](GRUPOS_CAMALEONAS.md) ya lo lograba para un desplazamiento fijo de la misma órbita sin reunión. Continúa abierto excluir los ciclos positivos que evitan el 1 y resolver la divergencia.

Desde esta carpeta se ejecutan el [control independiente](control_dobles.py) y la [cadena de Lean](comprobar_moviles.sh) con Mathlib local. El segundo comando incluye los controles de las ventanas móviles.

    python3 -B control_dobles.py --bits 9 --pasos 40 --tramo 12 --orden 96
    sh comprobar_moviles.sh --dobles

El [control con enteros](control_dobles.py) recorre todos los pares 1≤x<y≤512 en cuarenta pasos. Cuenta 4814381 prefijos con fases distintas, incluido el vacío. En 2483298 lecturas con dos discrepancias sucesivas, 30259 acaban en reunión inmediata y 4116 dan Z=0 con D distinto de cero. Contando ambas orientaciones relativas de la segunda discrepancia, se construyen también 65528 pares con cada posible palabra central de cero a doce bits y c entre 0, 1, 2 y 6. Una discrepancia adicional fija el final. Se cotejan 425156 separaciones modulares sobre períodos de 2 a 96. La [salida](evidencia_dobles.txt) tardó 13,41 s y ocupó 13036 KiB de máximo residente. El máximo de la expresión de (4) tras sustraer 1001B fue −1003 en esta muestra de pares consecutivamente enumerados. El control no calcula K.

Con Lean 4.32.2 y Mathlib local se reprodujeron las [22 consultas de axiomas](axiomas_dobles.txt) de los doce módulos nuevos sin `sorryAx`. La compilación desde una carpeta temporal vacía con los controles anteriores y el nuevo duró 217,79 s. Usa la [extracción de las dependencias](ORDEN_EXACTO_CAMALEONAS.md#reproducción) de las copias. Con los módulos de ciclos y del Ratón completo ya preparados se repitió en 77,21 s. Los máximos residentes por proceso fueron 5114788 y 2687472 KiB. La segunda revisión de los doce módulos con `LEAN_NUM_THREADS=1 leanchecker --verbose` tardó 51,91 s. Reutiliza el núcleo de Lean.
