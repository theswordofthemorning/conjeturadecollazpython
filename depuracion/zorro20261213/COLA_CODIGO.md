# Ratón, Leonas, Cigarras y Vicuñas · Cuánto tarda la primera hoja de código menor

17 de diciembre de 2026 · C257, B248 y A247 · [Primer código](PRIMER_CODIGO.md) · [Frecuencias a plazo fijo](RADIO_ENLACES.md)

## C257 · El orden de la cola

Sea T la mitad en los pares positivos y (3x+1)/2 en los impares, prolongado después de 1. Elegir p uniforme en [2^h,2^(h+1)) con p≡3,5,7 módulo 8, h≥3. En x=81p+20, w=2p+1, tomar todas las hojas terminales por P,D,R,V desde cada Tⁱx con 0≤i≤H. Escribir τ(p) para la primera fecha con una hoja de código distinguido inferior a w, o infinito si nunca ocurre. La bajada libre no consume fechas.

Poner θ=log₃2, β=−θ log₂θ−(1−θ)log₂(1−θ) y

    f(H) = 2^((β−1)H) / (1+H)^(3/2).

**Para cada entero fijo C≥0 hay constantes positivas tales que, uniformemente al crecer H con H≤h+C,**

    Pr_h(τ>H) = Θ_C(f(H)).

En particular la cola de las [densidades límite](RADIO_ENLACES.md) tiene ese orden. En H=h hay Θ(2^(βh)/h^(3/2)) índices sin tal hoja. Para H=⌊6h/5⌋ queda la cota superior O(2^(βh)/h^(3/2)) en número de índices. La cota inferior aquí probada no cubre ese exceso creciente.

La condición es sobre las hojas del propio lado. Tener una hoja menor da una reducción por [inducción](INDUCCION_IMPARES.md) y un enlace. Otros lectores pueden dar ese enlace incluso cuando τ>H. No se deduce una cota inferior para los mínimos de la red ni que τ sea finito en cada origen.

## B248 · La cota superior

Para una palabra de j paridades con r impares escribir

    2^j Tʲx = 3^r x + b,        0 ≤ b ≤ 3^r 2^(j−r) − 2^j.                 (1)

Al añadir un par b no cambia. Al añadir un impar se sustituye por 3b+2^j. Esto prueba la cota por inducción. Para p≥16 y j≤h se tiene Tʲx ≤ 84p·3^r/2^j. Si 28·3^r≤2^j, **cualquier** hoja desde esa fecha da un elegido inferior por [el recorte en 3p](RADIO_ENLACES.md#b247--acotar-las-ramas-y-conservar-las-decisiones-verticales). Un fallo hasta H obliga a 28·3^r>2^j en cada prefijo hasta m=min(h,H).

Al quitar el filtro de elección las palabras de m pasos se reparten uniformemente. En efecto, añadir 2^i al origen conserva i paridades e invierte la siguiente por la pendiente impar después de dividir por 2^i. El coeficiente 81 es impar y en la franja hay 2^h índices. El filtro cuesta a lo sumo el factor 8/3 para una cota superior.

### Una estimación que se usará dos veces

Usar sólo como ley de conteo bits independientes de probabilidad θ de impar. Poner Sⱼ=rⱼ−θj. La [estimación de permanencia](LONGITUD_PREFIJOS.md#una-estimación-de-permanencia) vale para S y −S. Para a,b≥0,

    Pr(min Sᵢ≥−a en 0…m, Sₘ+a en [b,b+1)) ≤ K(a+1)(b+2)/(m+1)^(3/2).       (2)

En el primer tercio se exige permanecer sobre −a. En el último, al leer hacia atrás, las sumas de los incrementos finales no superan b+1. Fijados ambos extremos, en el tercio central la masa en un intervalo de longitud uno es O(1/√(m+1)) por el máximo binomial. Se absorben los tamaños pequeños en K. Se permite cambiar un extremo abierto por uno cerrado ajustando K.

Tomar a=log₃28 y sumar sobre b entero no negativo. Cada palabra tiene masa 2^(−βm)(θ/(1−θ))^Sₘ. Al dividir por esa masa, la suma sobre b converge por el factor geométrico. Quedan O(2^(βm)/(m+1)^(3/2)) palabras. Esto da la cota superior, también para H>h usando m=h.

## La cota inferior y el problema de las hojas gratuitas

Una trayectoria alta en T puede leer una hoja baja. Se controlarán las hojas a través de **todas** las visitas a 20 módulo 27 en la [ventana exacta](PREFIJO_EXACTO.md). Para cada hoja s>1 hay una visita Z=27a+20 a una fecha entre 2 y H+λ(Tᴴx)+2. Si r=ν₂(s+1), la [identidad de fuente](DICCIONARIO_FUENTE.md) da

    4Z+1 = 3F(s),    r = ν₃(4Z+1)−1,    s+1 = (4Z+1)(2/3)^r / 3.             (3)

Un valor de Z grande basta si el exponente ternario es moderado. A continuación se aseguran las dos cosas. Primero se resuelve cómo terminar la palabra en el corte de la franja.

### Cierre en un número fijo de cifras

Para el C del enunciado fijar k≥C+13 y t=k+C. Hay una potencia d de tres módulo M=2^(t+4) tal que **para todo inicio B** existe 0≤j<2^k con

    T^t(B+dj) ≡ 11 módulo 16.                                                 (4)

El conjunto G de argumentos favorables módulo M contiene exactamente un elemento sobre cada residuo módulo 2^t. Al fijar los t bits bajos, el coeficiente de los cuatro altos es impar por (1).

Tomar B y d independientes uniformes módulo M para este conteo auxiliar. Si i≠j son menores que N=2^k, los puntos B+id y B+jd son uniformes en los pares congruentes módulo 2^ν₂(i−j). En efecto, el primero es uniforme incluso fijado d, y la diferencia recorre uniformemente los múltiplos de ese módulo. Cada clase tiene proporción 1/16 en G. Así las dos indicadoras son independientes. En N/2 intentos la probabilidad de cero éxitos es a lo sumo 30/N por la varianza.

Si un d impar falla para algún inicio durante N intentos, hay al menos N/2 inicios distintos que fallan durante N/2 intentos. Basta desplazar el inicio de cero a N/2−1 veces. Son distintos porque d es impar. Su fracción entre los M residuos es a lo sumo 60M/N²=960·2^(C−k)<1/4. Las potencias de tres ocupan M/4 residuos. Esto último sigue de ν₂(3^(2^a)−1)=a+2 para a≥1 por factorización sucesiva. Queda probado (4). Fijar un exponente e para d y poner R=M/4.

### Un comienzo alto y un tramo de peso prescrito

Fijar un entero A grande, elegido más abajo, y después un K grande. Aplicar [los bloques de tres pasos](FECHA_ELEGIDA.md#los-k-bloques-de-tres) con

    p=(8^(K+1)u−9)/27,    8^(K+1)u ≡ 9 módulo 27,    D=3K+3.

Esto fija una clase de p módulo 2^D, con p≡5 módulo 8. La semilla x es 24·8^K u−7. La hoja inicial 54p+13 tiene código w. En las fechas anteriores a 3K todas las hojas s cumplen s≥27w−14, pues cada bloque aún empieza en un múltiplo de ocho en el parámetro. Para esto no se necesita la condición final de la construcción que prescribe una primera fecha. Se tiene

    y=Tᴰx=27·9^K u−7,   y≡−7 módulo 3^(2K+5),   y≥81p(9/8)^(K+1).

La última desigualdad también se ve por los 2K+2 impares del prefijo. Las visitas hasta D−2 ya quedan cubiertas por la ventana del plazo 3K−1. En D−1 se tiene 18·9^K u−5, que no es 20 módulo 27.

Tomar n=H−D−t, que tiende a infinito. Después de D prescribir n bits con

    Sᵢ≥0 en 0…n,    rₙ=W,    ⌈θn⌉ ≤ W < ⌈θn⌉+R,    W≡e−(2K+6) módulo R.              (5)

En particular 0≤Sₙ<R. Bajo la ley auxiliar, (5) tiene probabilidad al menos c_R(n+1)^(−3/2) para n grande. La masa del peso W es al menos una constante por 1/√n por Stirling. Cada palabra de ese peso admite una rotación desde un mínimo de las sumas parciales con todos los prefijos no negativos. Contar pares de palabra y desplazamiento pierde a lo sumo un factor n.

Al fijar el comienzo y esta palabra queda una clase de p módulo 2^(D+n). Al aumentar p en ese módulo, T^(D+n)x aumenta en 81·3^(2K+2+W). Por la congruencia de (5) este paso es d módulo M. Todas las estimaciones de (5) son uniformes en la clase elegida. En cada intervalo de 2^(D+n+k)=2^(H−C) índices podemos elegir uno de los N levantamientos para lograr Tᴴx≡11 módulo 16. El [reloj final](PLAZO_HOJAS.md) da λ=2. Una hoja 1 exigiría T^(H+2)x igual a 1 o 5, imposible pues Tᴴx es grande y sus dos primeros pasos son impares.

Quedan t+4 fechas tras la palabra de (5). Son una cantidad fija. El control siguiente se impone para **todas** sus continuaciones, antes de escoger el levantamiento.

### Ventanas con exponente ternario grande

Para i entre 0 y n+t+4 escribir Yᵢ=Tⁱy y z=max(0,⌊Sᵢ⌋), prolongando las sumas con la continuación considerada. Queremos descartar simultáneamente los sucesos

    ν₃(4Yᵢ+1) ≥ A+z.                                                          (6)

Se descartan mediante condiciones sobre los bits que son necesarias para (6) en cualquier representante de la clase.

**Comienzo corto.** Para i<A/4 elegir 2K+5≥A. Por (1), (6) exigiría que 3^A dividiera 4b+2^i−28·3^r. Su valor absoluto es menor que 33·3^i, pues b≤3^i−2^i también por inducción. La expresión no se anula. En efecto, partiendo de −7 y aplicando las ramas prescritas, incluso como fracciones, habría que alcanzar −1/4. En cuanto sale un denominador par reducido, se duplica en cada paso. Mientras se permanece en enteros sólo se pueden seguir las paridades del ciclo −7, −10, −5. Desde ninguno de esos tres se llega a −1/2 en un paso y desde un entero no se llega a −1/4 en uno. El argumento entero equivalente se verifica en [VentanaTernaria.cuarto](VentanaTernaria.lean). Así (6) es imposible para A suficientemente grande.

**Resto.** Para i≥A/4 mirar las últimas ℓ=min(i,A+z) paridades. Si su peso es r y su término aditivo b, entonces (6) implica

    3^r divide 4b+2^ℓ.

Esto usa r≤ℓ y (1) desde el comienzo de esa ventana. Fijado r, hay a lo sumo 4·2^(ℓ−r) palabras de ese tipo. El cociente es un entero positivo de ese tamaño como máximo por (1) y b determina la palabra con el peso fijado. Para la inyección, recuperar el primer bit por b módulo 2, quitar su aporte y dividir por dos. [Lean](VentanaTernaria.lean) verifica la cota de b y la inyección.

Por tanto la probabilidad auxiliar de las palabras que se eliminan en esa ventana está acotada por

    4 Σ_{r=0}^ℓ θ^r [2(1−θ)]^(ℓ−r) ≤ 4(ℓ+1)ρ^ℓ,     ρ=max(θ,2−2θ)<1.          (7)

### Suma sobre las posiciones con el mismo comienzo y final

Para i≤n y z fijo, separar los primeros i−ℓ bits, la ventana y los últimos n−i bits. En el primer tramo hay que permanecer sobre cero y acabar entre 0 y z+1+ℓ. Sumando (2), su probabilidad es a lo sumo

    K₁(z+ℓ+2)² / (i−ℓ+1)^(3/2).

El último tramo, trasladado para comenzar a altura z+1, ha de permanecer sobre cero y acabar entre 0 y R+1. Por (2) cuesta a lo sumo

    K_R(z+2) / (n−i+1)^(3/2).

Estas dos condiciones ampliadas y la de (7) dependen de bloques disjuntos. Se pueden multiplicar. Se usan ahora ℓ≥(A+z)/5, pues z≤i e i≥A/4, y

    (i−ℓ+1)⁻¹ ≤ (A+z+1)/(i+1),
    Σ_{i=0}^n [(i+1)(n−i+1)]^(−3/2) ≤ K₂/(n+1)^(3/2).

La segunda desigualdad sale al partir la suma por la mitad. Con ello la probabilidad de eliminar palabras de (5) por alguna ventana hasta n es a lo sumo

    K'_R (n+1)^(−3/2) Σ_{z≥0} (A+z+2)^6 ρ^((A+z)/5).

Para n<i≤n+t+4, z≤R+t+4. Se comienza con n suficientemente grande, de modo que ℓ=A+z y la ventana incluye los i−n bits añadidos, tomando A>t+4. Para el prefijo de longitud i−ℓ vale la primera cota y no hace falta el último tramo. Imponer esos bits externos en (7) cuesta a lo sumo (1−θ)^(−t−4) por condicionamiento. Se suman las a lo sumo 2^(t+4) continuaciones y las t+4 fechas. El resultado sigue siendo a lo sumo una constante dependiente de t,R por la misma serie y (n+1)^(−3/2).

Elegir A de modo que la suma de las dos cotas sea inferior a la mitad de la cota inferior de (5). Esto se puede hacer porque la serie tiende a cero. La elección es independiente de K y n. Con ello queda masa al menos c_R(n+1)^(−3/2)/2.

### Vuelta a las hojas y al índice real

En las palabras restantes se tiene Yᵢ≥y·3^Sᵢ. Como Sᵢ≥−(t+4) y z=max(0,⌊Sᵢ⌋), el factor 3^Sᵢ(2/3)^z es al menos 3^(−t−4). En cada visita relevante desde D, por (3) y la exclusión de (6),

    s+1 ≥ (4/3)·81p·(9/8)^(K+1) · (2/3)^A · 3^(−t−4).

Tomar K tan grande que esto supere 81p. Se conservan las condiciones anteriores de K. En particular s≥27w−14, suficiente para C(s)≥w por [la marca de los bloques](FECHA_ELEGIDA.md#antes-de-los-bloques). Las fechas anteriores y la hoja 1 ya están cubiertas. Esto justifica la ausencia de una hoja menor para **el mismo** p que realiza el cierre.

Cada palabra restante tiene masa a lo sumo una constante dependiente de R por 2^(−βn), pues su peso difiere de θn en menos de R. Hay al menos una constante por 2^(βn)/(n+1)^(3/2) palabras. Dan índices distintos en cada intervalo de longitud 2^(H−C), por sus prefijos distintos. La franja se parte en 2^(h−H+C) de esos intervalos. Al dividir por 3·2^(h−3) y usar n=H−D−t se obtiene la cota inferior anunciada. Los parámetros k,R,A,K se fijan antes de hacer crecer H. Las constantes resultantes pueden ser muy pequeñas.

## A247 · Comprobaciones y límites

[Control de palabras y bloques](control_cola_codigo.py) · [Cierre](cierre_cola.py) · [Resultados](evidencia_cola_codigo.txt) · [Cruces por franja](cruce_cola_codigo_20261217.jsonl) · [Axiomas](evidencia_lean_cola_codigo.txt)

Se compara el fallo F con la condición necesaria G de respetar la barrera 28·3^r>2^j en todos los prefijos. Un voto por p elegido en la misma franja, primero a h−4 y después a h. Se verifica G por recurrencia y por paridades efectivas. La intersección es F. No se interpreta G como un fallo certificado.

| h | Votos | F en h−4 | G en h−4 | F en h | G en h |
|---:|---:|---:|---:|---:|---:|
| 12 | 1536 | 788 | 1504 | 577 | 1413 |
| 14 | 6144 | 2756 | 5840 | 1963 | 5282 |
| 16 | 24576 | 9362 | 22608 | 6978 | 18340 |

En h=16 el exceso G−F baja de 13246 a 11362. El cálculo de ventanas hasta 16 incluye todas las palabras, con 266 candidatas a la divisibilidad de (7) entre las 65536 de longitud 16. Para la prueba de bloques se toma el cierre directo en h=H+4 con Tᴴx≡11 módulo 16 y peso central redondeado hacia arriba. En n=16 hay 961 palabras. Con un bloque de inicio, 755 pasan la prueba de tamaño en todas las visitas relevantes y las 206 restantes conservan igualmente el código. Con ocho y con 32 bloques las 961 pasan ya la de tamaño. Se cotejan las hojas por dos métodos. En el control separado de (4), k=4 no basta para C=0,1,2. Con k=6 sí hay pasos que funcionan para los tres valores de C.

La demostración de la cola es escrita. Lean certifica tres lemas sobre palabras. Los controles finitos examinan la aritmética de la construcción y de los recuentos. No fijan las constantes analíticas ni requieren que Collatz sea cierta.

```sh
set -eu
R=$(mktemp -d)
python3 -B control_cola_codigo.py --ventana 16 --bloques 1 8 32 --largos 0 4 8 12 16 --alturas 8 10 12 14 16 --salida "$R/votos" > "$R/cuenta"
python3 -B cierre_cola.py --bits 4 6 7 8 9 10 --excesos 0 1 2 >> "$R/cuenta"
cmp "$R/cuenta" evidencia_cola_codigo.txt
cmp "$R/votos" cruce_cola_codigo_20261217.jsonl
```

Compilar VentanaTernaria con Lean 4.32.2 siguiendo [la preparación aislada](CUATRO_INTERMEDIOS.md#reproducción).
