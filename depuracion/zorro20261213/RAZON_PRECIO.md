# Ratón, Leonas, Cigarras y Vicuñas · Dos leyes discretas para el precio relativo

17 de diciembre de 2026 · C177, B168 y A167 · [Precio mínimo](PRECIO_MINIMO.md) · [Flecha local](FLECHA_LOCAL.md) · [Evidencia](evidencia_razon_precio.txt)

En los positivos usar T(x)=x/2 en pares y (3x+1)/2 en impares, prolongado tras 1. Para cada terminal m>1 sea H(m) el menor techo de la red P,D,R,V que lo une a algún positivo menor, con valor ∞ si falta. Una activación de precio cₙ=24n+17 sin cierre pierde un único mínimo m, cuyo H(m)=cₙ.

## Enunciado

Hay dos leyes de probabilidad discretas λ y P sobre los racionales q≥4/3 de la forma 2ᵘ3ᵛ, con u,v enteros.

- Tomar uniformemente una activación sin cierre entre cₙ≤M. Cuando M→∞, el par (cₙ/M,cₙ/m) converge en distribución al producto de la uniforme en [0,1] y λ.
- Tomar un terminal uniforme 1<m≤X. Cuando X→∞, el par (m/X,H(m)/m) converge en distribución al producto de esa uniforme y P. Los casos de precio infinito tienen densidad relativa cero.

Los átomos, medias y colas satisfacen

    Σ q λ(q) = 2,             P(q) = q λ(q)/2,
    λ((t,∞)) ∼ 24 cκ / t²,   P((t,∞)) ∼ 24 cκ / t.

Por tanto la media de la ley P es infinita y la de 1/q bajo P es 1/2. Se trata de convergencia débil. En general el precio dividido por el terminal se acerca al átomo con una corrección aditiva en el numerador. Una desigualdad estricta en el punto de salto no se puede transferir directamente a las muestras.

## El precio se vuelve afín sobre clases de índices

En cₙ−1 sean a,b los mínimos de las componentes de sₙ y dₙ=18n+13. [RazonPrecio](RazonPrecio.lean) recupera m=máx(a,b) en las activaciones sin cierre, prueba que m determina n y obtiene 4m≤3cₙ+1 de m≤dₙ. También verifica que los mínimos hasta X≤M son exactamente los terminales sin pérdida de precio ≤M.

Aplicar la [decisión local](FLECHA_LOCAL.md) con t pasos directos y 2t inversos, primero a t fijo. Salvo las decisiones pendientes, para n suficientemente grande todos los tests dependen sólo del residuo de n en un módulo fijo. En efecto, igual que en la [partición para las longitudes](LEY_LONGITUD.md), sólo hay un número finito de congruencias y comparaciones afines, aquí sin techo libre. Una comparación afín en una variable se estabiliza en cada progresión. Los cierres son o(M) por la [suma de períodos](SUMA_PERIODOS.md), por lo cual ninguna progresión completa estabilizada da cierre.

El mínimo perdido en una decisión completa tiene forma m=u n+v con u>0. Para ver además la forma de q=24/u, sea gᵢ(x)=3^rᵢ/2ⁱ la ganancia de las primeras i paridades.

- Si a>b, el origen m=a tiene primera marca n. Para una fecha fija i se tiene Tⁱ(m)=27n+20. La pendiente da u gᵢ(m)=27 y q=(8/9)gᵢ(m).
- Si a<b, la decisión local tuvo que hallar una primera marca k desde dₙ. Entonces m=b y se conocen i,j con Tⁱ(m)=Tʲ(dₙ)=27k+20. Luego u gᵢ(m)=18 gⱼ(dₙ) y q=(4/3)gᵢ(m)/gⱼ(dₙ).

Las fechas incluyen los dos pasos desde la entrada hasta la visita. Los bits de los tramos considerados quedan fijos al refinar la clase si hace falta. Por tanto q tiene la forma anunciada y cₙ/m→q. Dos decisiones en una misma progresión refinada dan la misma pendiente por unicidad de m en infinitos índices. La condición 4m≤3cₙ+1 implica q≥4/3.

Pesar las progresiones certificadas por su frecuencia entre índices. Al aumentar el plazo se conservan los resultados anteriores y la masa pendiente tiene límite superior que tiende a cero por la estimación de activaciones incompletas. Resulta una probabilidad λ, suma de masas en un conjunto numerable. En cada progresión, cₙ/M recorre la uniforme en el límite. Esto da la primera ley conjunta, pues los casos omitidos pueden hacerse arbitrariamente raros. El mismo argumento da aproximaciones racionales inferiores de las masas, con error total controlado por lo que falta para sumar uno.

## Cambiar la unidad de muestreo

Sea N(X,M) el número de mínimos 1<m≤X de la red bajo M. Para K≥1 fijo, M=⌊KX⌋, cada progresión certificada de pendiente q aporta a las pérdidas hasta M de terminales hasta X su frecuencia entre índices multiplicada por X mín(K,q)/24+O(1). A plazo fijo hay sólo un número finito de progresiones y los casos pendientes cuestan una fracción de M que se puede hacer arbitrariamente pequeña tras pasar al límite. Restar estas pérdidas del total X/12+o(X) de terminales da

    f(K)=lim N(X,⌊KX⌋)/X = (2−Σ λ(q) mín(K,q))/24.

Como N≤A y la [cota sin circuito](LIMITE_CADENAS.md) da f(K)=O(1/K), al crecer K resulta Σ q λ(q)=2. En particular, incluso sin techo de precio, para cada progresión certificada de frecuencia d el conjunto de terminales perdidos tiene densidad d q/24 entre los enteros. En efecto, m=u n+v es estrictamente creciente y las pérdidas son inyectivas. La suma de estas densidades es 1/12. Agotar por familias finitas muestra que el complemento entre terminales tiene densidad cero, aun si se incluyen en él todos los casos de precio infinito. En cada progresión los m/X se reparten uniformemente. Al normalizar por la densidad de terminales se obtiene P(q)=qλ(q)/2 y la segunda independencia.

## La cola por cambio de escala

Al crecer K, la [ley de los mínimos](MINIMOS_ESCALA.md) implica f(K)∼cκ/K. Para justificar el orden de los límites, dada cualquier sucesión Kᵢ→∞ tomar Xᵢ suficientemente grande para aproximar f(Kᵢ) con error ≤1/(iKᵢ) y para que Kᵢ B(Xᵢ)/Xᵢ≤1/i. El equivalente se aplica en esa diagonal con Mᵢ=⌊KᵢXᵢ⌋.

Sea T₀(t)=λ((t,∞)). La fórmula de f se reescribe

    24 f(K) = Σ λ(q) (q−K)₊ = ∫_K^∞ T₀(t) dt ∼ 24 cκ/K.

Por monotonía, para cada u>1 las medias de T₀ sobre [K,uK] y [K/u,K] acotan T₀(K) por abajo y arriba. Tras multiplicar por K², sus límites son 24cκ/u y 24cκu. Hacer u↓1 da la cola de λ. Como 2P((K,∞))=K T₀(K)+24f(K), queda la de P.

Por los [dos](CONTINUACION_TERNARIA.md) [extremos de c](MAXIMO_TERNARIO.md) y el [factor κ](FACTOR_MARCAS.md),

    0,017042904559 < cκ < 0,026132052606.

En particular la [ventana de marcas](VENTANA_MARCAS.md) da más de 0,017042904559 X^0,88 mínimos hasta X para M=⌊X^1,12⌋ y X suficientemente grande. La afirmación no exige fijar cuándo cae su órbita.

## Medición y límites

El [control](control_razon_precio.py) obtiene las ganancias a partir de las primeras marcas de las dos ramas del emparejamiento acumulado. Entre las primeras 100000 activaciones se observan 142 pendientes, con 41666 casos de 3/2 y 25001 de 4/3. Se comprueban los márgenes de cκ con fracciones. Las leyes límite y la deducción de sus colas son pruebas escritas. El paso por las progresiones no afirma que todos los terminales tengan precio finito.

Los [dos primeros precios](DOS_PRECIOS.md) y el [tercero](TERCER_PRECIO.md) permiten [seleccionar el puesto central](RANGO_PRECIO.md) por congruencias.
