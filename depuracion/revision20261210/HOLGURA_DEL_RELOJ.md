# Vicuñas. La primera pérdida de la garantía se aleja de M log₂3

Fijemos una de las [dos referencias](OPTIMO_DE_LA_PROGRESION.md). A M cifras ternarias fijadas, sean D₆₄ y D₂ las [primeras fechas](RELOJ_DEL_PRIMER_TRIT_LIBRE.md) en las que algún representante arbitrariamente grande puede mejorar el coste de A o añadir un quinto origen hasta 2x. Escribamos τ(M,H)=min(D₆₄,D₂) y τ(M)=inf sobre H≥2. La progresión binaria se ajusta a x≡−1 mod 2^(H+3) en cada H. En el atajo T y sobre M≥2 se cumple

    τ(M) − M log₂3 → +∞.

En particular, para garantizar ambas exclusiones hasta el paso D, en x suficientemente grandes, la [cota de precisión](PRECISION_DEL_COSTE_OPTIMO.md) admite un ahorro aditivo de cifras que tiende a infinito con D, uniformemente en H. En efecto, para cualquier L fijo, M=⌊D log₃2⌋−L ya cumple τ(M)>D para todo D suficientemente grande. La tasa lineal óptima sigue abierta. La [construcción de subclases](PRESUPUESTO_INVERSO_UNIFORME.md) impide ahorrar hasta hacer M sublineal en D, pues da un visitante menor en el sitio cero con h≤⌊19M/6⌋+14.

## Número de cifras M que pueden fallar con holgura limitada

Sea U≥0 y supóngase h≤M log₂3+U. En la primera frontera de M cifras netas, el camino firmado de j pasos contiene v salidas pares. El corte es b=(r+q)3ᵛ−qd, con 1≤d≤2ᵛ, y el tramo positivo del mapa escalado T_q hasta b usa t pasos con s impares. Así M=s−v, R=2ᵗ/3ᴹ>2 y 0<a₀<(r+q)R. Estas identidades y la positividad proceden del certificado de la referencia y se aplican también antes de fijar 3∣a. Sean ℓ=h−j−t los pasos posteriores a la frontera en sentido inverso. La pendiente final es al menos R(2/3)ˡ y para fallar debe ser menor que K≤64. Por tanto j<U y, con p=log₃2,

    R < 64ᵖ 2^((1−p)(U−j)).

Para cada palabra firmada hasta j fijamos b y llamamos A al lado derecho multiplicado por r+q. Hay menos de A orígenes enteros positivos a₀ que considerar. Un recorrido de T_q desde a₀ que alcanza b más de una vez tiene un ciclo por b. Cada vuelta de longitud P y s' impares multiplica R por Λ=2ᴾ/3ˢ'. El producto de las correcciones del ciclo da Λ=∏(1+q/(3u)) sobre sus valores impares u. El primer impar tras b y sus posibles divisiones tiene u≤b, luego Λ≥1+q/(3b). La desigualdad ln(1+t)≥t/(1+t) para t>0 limita el número de llegadas con pendiente admisible por

    1 + (1+3b/q) ln(A/a₀).

La primera llegada tiene R>a₀/(r+q). Para una sola llegada se aplica la misma cota. Sumando sobre enteros a₀<A, la suma de ln(A/a₀) es ≤A por la integral de ln(A/u) en (0,A]. Para esa palabra firmada hay por tanto Oᵣ,ᵩ(3ᵛ·2^((1−p)(U−j))) llegadas. Cada llegada determina s y por tanto un solo M. No se requiere que las demás órbitas del mapa escalado terminen.

A H fijo hay Oᵣ,ᵩ,ᴴ(2^((1−p)U)) valores excepcionales de M. Para H arbitrario, sumando sobre todas las palabras binarias de j pasos se obtiene ∑3ᵛ≤4ʲ. Sumando sobre j<U, el total excepcional es Oᵣ,ᵩ(4ᵁ), independiente de H. En particular es finito para cada U, que prueba el límite. El mismo recuento con U variable da información adicional. Para H fijo y cualquier f(M)→∞, salvo un conjunto de M de densidad natural cero la holgura supera (log₂ M)/(1−p)−f(M). Uniformemente sobre H se obtiene (log₂ M)/2−f(M). Para verlo se descartan primero M≤√X y se usa la cota con U=c log₂ X−inf_{M≥√X} f(M) en el resto de M≤X. Cuando U<0 no hay excepciones.

## Cotejo finito independiente del horizonte

El [verificador](cotejar_holgura_del_reloj.py) usa la caja más sencilla a₀<(r+q)2ᵁ. El primer gasto de la última cifra termina en una inversión impar, por lo que a₀ es impar. Enumera los cortes firmados hasta j≤U y elimina pasos redundantes tras alcanzar −1. Cada paso eliminado es una salida impar que se suprime en ambos relojes y conserva M y R. Recorre las órbitas escaladas, detiene o enlaza cada una y, en los ciclos, contabiliza todas las vueltas que aún caben. Una vez reconstruida la frontera, el coste de la mejor continuación lo da la ficha del reloj. Para cada 2≤M≤18 se vuelve a calcular la fecha por el camino mínimo en el grafo de residuos.

Para 737902/6385 y U=5 sólo fallan las garantías conjuntas en M∈{2,3,4,5,6,7,8,9,15,17}. Ningún M≥2 admite un menor a<x con esa holgura. La [salida](evidencia_holgura_del_reloj.txt) incluye el caso U=4 y las fechas por objetivo. [Lean](VicunasTritLibre.lean) verifica la desigualdad para el factor mínimo del ciclo y la [prueba del óptimo](OPTIMO_DE_LA_PROGRESION.md) sustenta la caja positiva. La estimación de recuento y el límite tienen prueba escrita.
