# Cigarras y Vicuñas · Cuánto puede ganar la otra rama en una subida

18 de diciembre de 2026 · [Fuente ganadora](FUENTE_GANADORA.md) · [Sesgo centrado](SESGO.md) · [Desplazamientos](INCLINACION.md)

## 1. Una inversión que cambia el último paso

Adoptar la [ley global de la fuente](FUENTE_GANADORA.md#1-orientación-y-desempate). Desde la fecha 0 se eligen bits de probabilidad impar 3/4 y trits iniciales ξ de Haar independientes. El mapa es el atajo T, mitad en par y (3n+1)/2 en impar, incluso tras uno. Gⱼ=3^wⱼ/2ʲ es la pendiente de las primeras j letras y ξⱼ la coordenada ternaria de llegada. Una inversión se lee desde ese sitio, por 2y y (2y−1)/3, exigiendo divisibilidad. La ganancia es la pendiente de la palabra correspondiente hacia delante. El ensayo de visita por pendientes y términos independientes tiene fecha J.

**Lema de rama lateral.** Hay c,C,γ>0 absolutos tales que, con b(j)=j/log₂(j+2),

    P★(alguna inversión legal desde ξⱼ de ganancia ≥Gⱼ 2^(−γ b(j))
        vacía o de primera letra distinta de la última del origen)
        ≤ C exp(−c b(j)).                                               (1)

En consecuencia,

    P★(j<J<∞) ≤ C′ exp(−c′ b(j)).                                       (2)

En una primera visita en i>0, si el visitante tiene reloj positivo no puede compartir la última letra con el origen. La afinidad inyectiva del paso común obligaría a una visita en i−1. El precio de la inversión tiene que ser ≥Gᵢ. Sumar (1) sobre i>j prueba (2), por ejemplo por bloques diádicos. La misma estimación vale al condicionar a cualquiera de los padres, con cambio de constante. Una demora real en una población de enteros no tiene esta ley. El sesgo 3/4 es esencial aquí.

## 2. Sincronización con deriva positiva

Alinear dos caminos que parten de u y v=3ᵍu+d. El exponente g es entero y d racional con denominador potencia de tres. Leer el bit B de u y el bit C de v, que coincide con B si d es par y es opuesto en caso contrario. Para esos racionales se usa la paridad del numerador. El [estado actualizado](SESGO.md#1-el-reloj-con-sesgo) es

    g′=g+C−B,     2d′=3ᶜd+C−3^g′ B,                                   (3)

donde el exponente c en 3ᶜ es el bit C. El estado g=d=0 es absorbente. Llamamos realizable a un tramo si esas letras y relaciones se dan para dos enteros positivos. Sólo se necesita de esto que d sea entero cada vez que g=0.

**Lema auxiliar.** Uniformemente en estados iniciales con |g|≤ε h/log₂(h+2), la probabilidad de un tramo realizable de h pasos cuya primera sincronización es exactamente en h es O(exp(−c₀ h/log₂(h+2))) para algún ε,c₀>0. No hay condición de tamaño sobre d. El bit B se lee de una sucesión independiente bajo P★ antes de exigir realizabilidad.

### 2.1. Presupuesto de pasos fuera del nivel cero

Poner

    U=max(1, |d|/max(1,3ᵍ)).

En un acuerdo a nivel cero antes de sincronizar se tiene |d|≥1, luego log₂ U′−log₂ U≥B log₂3−1. En cualquier paso U≤4U′. En efecto, en (3) la cantidad max(1,3^g′) es ≤3ᶜ max(1,3ᵍ) y se aplica la desigualdad triangular al despejar d. Un paso que no sea un acuerdo a nivel cero reduce por tanto la cota de incremento en a lo sumo 1+log₂3 respecto de B log₂3−1.

La suma de B log₂3−1 es ≥νh/2, ν=(3/4)log₂3−1>0, salvo una probabilidad exponencialmente pequeña por la desviación de la binomial. Como U inicial es ≥1 y U final es 1, se necesitan al menos

    η h,     η=ν/[2(1+log₂3)]

pasos que sean desacuerdos o estén fuera del nivel cero.

### 2.2. Cuánto duran los acuerdos en los otros niveles

Tomar a>0 fijo pequeño y r=⌈a h/log₂(h+2)⌉. Si hay al menos r desacuerdos, la llegada a g=0 cuesta O(exp(−c₁r)) para ε≤a/4. En efecto, se decide si habrá desacuerdo antes de leer B. En los desacuerdos el salto C−B es +1 con probabilidad 1/4 y −1 con probabilidad 3/4. Se pueden tomar los bits de esos instantes de una sucesión propia independiente. Para cada posible número l≥r de desacuerdos se pide una suma ≥−l/4, con media −l/2. Se suman las colas sin condicionar al número final.

Con menos de r desacuerdos hay a lo sumo r+1 tramos de acuerdos a nivel fijo. Si g≠0 poner e=v₂(3ᵍ−1). Por factorización sucesiva vale e=1 para g impar y e=2+v₂(|g|) para g par, también para g negativo. Como |g|≤2h para h grande, e≤3+log₂ h. Si 0<v₂(d)<e, en cada acuerdo la valoración baja en uno. De ahí que entre todos los tramos haya a lo sumo (r+1)(3+log₂ h) pasos de esta clase.

Resta v₂(d)≥e en nivel no nulo, incluyendo d=0. Según B, se actualiza d por d/2 o (3d+1−3ᵍ)/2. Exactamente una opción deja valoración e−1 y la otra ≥e. La salida de esa región cuesta a lo sumo una espera geométrica con probabilidad de éxito al menos 1/4 en cada ensayo. Cada salida ocurre a lo sumo una vez por tramo. Para a bastante pequeño son necesarios ≥η h/2 ensayos en esa región, con ≤r+1 éxitos. Esto cuesta O(exp(−c₂h)), pues la posición de cada ensayo se decide antes de leer B y los éxitos dominan lanzamientos independientes de probabilidad 1/4. Se puede suministrar una sucesión de uniformes frescos en esas posiciones, colocando la opción de salida al principio de cada intervalo de muestreo. Concluye el lema auxiliar.

## 3. Acercar los relojes al origen

Fijar j grande y B≥1 que al final será γ b(j). Se usarán constantes independientes de B al estimar largos, pérdidas y tamaños de listas. Sea W la palabra de origen, de peso w. Poner R_m=G_m y q_W su desplazamiento normalizado en W(n)=Gⱼ(n+q_W). Por el [momento de raíz cuadrada](INCLINACION.md#21-un-conjunto-de-partida) y la desviación de la binomial se puede exigir, salvo probabilidad O(exp(−c₃B)),

    q_W≤2ᴮ,      R_m≥2^(δm) para m≥L=⌈C₀ B⌉ hasta j,

donde 0<δ<ν y C₀ se toma grande en función de δ. Se elige γ al final, de modo que j≥L y R_j>2ᴮ para j grande. Esto excluye inversiones con cero impares, incluida la vacía.

### 3.1. La inversión usa l≤w impares

Sea m el corte justo anterior a los últimos l impares de W, H=j−m. Escribir H+u para el largo de la inversión. La ganancia exigida en (1) impone

    u≤B−log₂ R_m.

Condicionado al prefijo hasta m, cada inversión de ese largo fija l y el resto del destino módulo 3ˡ. Este dato fija el numerador del sufijo de W módulo 3ˡ. Su q es ≤2ᴮ R_m por composición. Hay a lo sumo 1+2ᴮR_m posibilidades, cada una de probabilidad 4ᵘ veces el peso inclinado de la inversión. Al sumar a u fijo los pesos de las inversiones de H+u letras suman uno, incluyendo todos sus pesos en impares.

Para m≥L, tras sumar u, el coste es O(2^(3B−δm)) por prefijo. Promediar en los prefijos y sumar m da una pérdida exponencial en B para C₀ grande. Para m<L, escribir v=u−m. Siempre v≤B ya que R_m≥2^(−m). El caso v<−DB se elimina con la misma cuenta usando u<m−DB y R_m≤(3/2)^m. Basta D grande respecto de C₀. Quedan l=w−b con 0≤b≤L y largo j+v con |v|≤DB.

### 3.2. La inversión usa más de w impares

Cortarla en el impar w, con largo j+v. Para v<−DB usar la cuenta anterior con m=0 y el numerador de W completo, aunque W no empiece por I. Si v>DB, falta ganar un factor ≥2^(v−B). Al retirar w impares de ξⱼ las cifras restantes son uniformes para cada inversión compatible, condicionando en W. Por primer cruce el coste por inversión es ≤4^(B−v).

A v fijo hay ≤1+2ᵛ inversiones cortadas V con q_V≤2ᵛ, por separación entera. Para las de q_V>2ᵛ sumar primero sobre V. Cada una admite ≤1+2ᴮ palabras W por el resto del destino. Usar

    P★(W)4^(−v)=P★(V),      P★(q_V>2ᵛ) ≪ 2^(−v/2)

en palabras de largo j+v. En total cuesta O(4ᴮ 2^(−v)+2^(3B−v/2)). La suma en v>DB da otra pérdida exponencial, aumentando D. Sólo quedan inversiones recortadas con los mismos límites que al final de §3.1 y b=0.

### 3.3. Un número controlado de relaciones afines

Para cada uno de los O((B+1)²) pares (b,v) y cada inversión V restante, la compatibilidad fija e(W) módulo 3^(w−b). Hay a lo sumo 1+2ᴮ3ᵇ palabras W y el cociente de pesos es 3ᵇ4ᵛ. Por el momento uniforme de √q en las palabras de largo j+v se puede exigir q_V≤2^(EB) con pérdida exponencial en B, tomando E grande respecto de C₀,D. Al invertir hasta el nuevo corte, la fuente intermedia es

    n′=3ᵇ2ᵛ n + d,     d=3ᵇ2ᵛ q_W−q_V.

Tiene |d|≤exp(O(B)). Su denominador reducido divide 2^max(0,−v) por integridad de n,n′ en cualquier realización de las letras y residuos. Existen tales realizaciones para todo test finito por el teorema chino del resto, tomando n grande para la positividad. Hay por tanto ≤exp(O(B)) relaciones posibles.

## 4. El último paso tiene que coincidir

Para v≥0 avanzar v letras en n′, para v<0 avanzar −v letras en n. En ambos casos quedan caminos de igual longitud h=j+min(0,v). La pendiente relativa es una potencia de tres, de exponente inicial O(B). El aditivo tiene denominador potencia de tres por integridad. La lista de posibles estados iniciales sigue siendo de tamaño ≤exp(O(B)), incluso enumerando todas las letras del desfase. Las letras de n aún no leídas son independientes antes de exigir cualquiera de las condiciones que seleccionaron la relación.

El estado final es (0,0) por la igualdad de las pendientes y los destinos. Si la primera letra de la inversión era distinta de la última de W, la sincronización tuvo que ser exactamente al final. Una sincronización anterior habría forzado letras iguales en los dos caminos hasta el término. Aplicar el lema de §2 en cada estado. Puesto que h=j+O(B), se puede fijar γ>0 tan pequeño que los exponentes iniciales quepan en el margen ε y la unión sobre exp(O(B)) estados conserve una cota exponencial en j/log₂(j+2). Las pérdidas anteriores ya eran exponenciales en B. Esto prueba (1).

El argumento de los niveles no nulos se comprueba por la actualización de los racionales. En el nivel cero se usó la integridad de d durante un tramo realizable. No se extendió esa condición a todos los estados racionales arbitrarios.
