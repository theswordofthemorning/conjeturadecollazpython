# Ratón, Cigarras y Vicuñas · Repartir los pasos adicionales entre fechas y rutas

17 de diciembre de 2026 · C250, B241 y A240 · [Reloj sesgado](RELOJ_SESGADO.md) · [Peso fijo](SUFIJO_VISITANTE.md) · [Lean](PlazoSesgado.lean)

**Se pueden prolongar simultáneamente el plazo común de las tres ramas y el del blanco de los visitantes en ⌊h/40000⌋ pasos, manteniendo todas las rutas de A239.** El visitante sigue teniendo fecha libre y hasta r+1 impares. Con plazos distintos por ruta se cubren los índices hasta ⌊h/1250⌋.

## Parámetros y resultado

Se mantienen el mapa T en positivos, los relojes independientes desde cero, la población de t y la [tabla de orígenes de A239](RELOJ_SESGADO.md#población-y-enunciado). En particular h=5n, s=⌈2h/125⌉, r=⌊3(h+5)/200⌋+1, H=⌊122(h+5)/125⌋+1. La divisibilidad 3^(r+4)∣t y el prefijo 2³⁰∣X+2 no cambian. Tomar u real fijo y F entero fijo con

    0≤u≤9/40000,   F≥0,   η=0,976+u,
    Hᵤ=H+⌊uh⌋,    B=H+⌊9h/40000⌋+F+1.

Para B241 se cuentan los t que satisfacen a la vez los tres requisitos siguientes.

1. El par directo de t no se reúne hasta Hᵤ. Ningún par directo de K_d se reúne hasta Hᵤ−d−1, para todo 0≤d≤s−7.
2. Las tres uniones X, Y, Z de sitios de **todas** las rutas 0≤d≤⌊h/1250⌋ son disjuntas dos a dos. Se incluyen ambas trayectorias de cada fila desde la fecha cero hasta la indicada.

   | Índice de origen | Última fecha en ambas trayectorias | Última fecha relativa |
   |---|---|---|
   | t | B | B−s |
   | K_d | B−d−1 | B−s |
   | L_d | B−d | B−s |

3. Ningún uᵢ ni yᵢ con i∈R, i<K₀, alcanza un Tᵏ(u_{K₀}) con 0≤k≤Hᵤ−1 usando hasta bₕ impares. La fecha del visitante sigue libre.

En el requisito 2 la coincidencia de las últimas fechas relativas usa a=s−d−1 y a+1 para las alineaciones de K_d y L_d. No se impone sincronía a los encuentros. El presupuesto es cualquier entero 0≤bₕ≤r+1. Con L=log₂3 y H₂ la entropía binaria, definir

    p=(η/L−0,016)/(η−0,016),
    E(η)=1−η−0,015L+(η−0,016)H₂(p).

El número de t es Θ(2^(E(η)h)/√h) cuando h crece por múltiplos de cinco, con constantes uniformes en el presupuesto. El mismo orden vale si en 2 se pide solamente el plazo común Hᵤ para las rutas de A240.

## C250 · Prolongar con bits equiprobables tras la capa de peso fijo

Fijar los primeros treinta pasos desde X como en [C242](SALIDA_CRUCE.md#c242--controlar-en-conjunto-la-salida-de-17). Hasta Hᵤ usar M=Hᵤ−s−30=(η−0,016)h+O(1) bits libres de X. Primero se toman independientes con parámetro p y luego se condiciona al peso

    mₕ=⌈Hᵤ/L⌉−s−29+C=pM+O_C(1),

con C entero suficientemente grande y fijo. La derivada de p respecto de η es 0,016(1−1/L)/(η−0,016)²>0. Las desigualdades 79247/50000<L<79249/50000 en los dos extremos dan 0,62477<p<0,62479. Por ello rigen C249 y B240 del [reloj sesgado](RELOJ_SESGADO.md).

### La parte de la capa que se conserva

Detallamos por qué se puede cambiar H en [A238](SUFIJO_VISITANTE.md#a238--el-mismo-orden-en-los-dos-extremos-del-presupuesto). El peso prescrito sigue a distancia acotada de la media. Stirling da probabilidad Θ(1/√M) de esa capa y todas sus palabras son equiprobables. En sucesos sobre un conjunto prefijado de k≤M/2 bits, el cociente entre la masa condicionada y la original es a lo sumo (1+o(1))√(M/(M−k))≤3/2, usando el máximo binomial en los M−k restantes.

- Para X frente a Y y todos los Zₐ la probabilidad de algún primer cero en la primera mitad libre es menor que 1/2 antes de condicionar por [B238](UMBRAL_VISITANTE.md#b238--ajustar-la-probabilidad-de-impar-al-presupuesto), pues (1−p)/p<47/78. En la capa se pierde menos de 3/4. Para el primer cero tardío se aplican las dos cotas de [A238](SUFIJO_VISITANTE.md#conservar-los-dos-requisitos-de-separación-en-la-capa) con t₀=⌊M^(1/4)⌋. Tanto la cola geométrica de razón 2√(p(1−p)) desde t₀ como M·3^t₀ p^⌊√M⌋ son menores que cualquier potencia inversa de M para M grande. La unión sobre O(h) comparaciones y el cambio de ley cuestan o(1).
- Frente al visitante con b=r+1 los argumentos de [A238](SUFIJO_VISITANTE.md#que-no-entren-visitantes) hasta s no cambian. De s a ⌊h/20⌋ sigue valiendo 0,001(L−1)+0,034(pL−1)>0. Para i posterior hasta Hᵤ, las ventanas de ⌊h/32⌋ pasos son libres porque 1/20−1/32>0,016 y su peso medio antes de condicionar supera b en una cantidad lineal. La probabilidad de alguna ventana insuficiente sigue siendo o(1) en la capa.
- En el mismo tramo final tomar k=Hᵤ−i y γ=(1−Lp)/2>0. La cola de los k bits finales da log₂(Tⁱ(uₜ)/uₜ)≥3LC/4+γk salvo pérdida O(exp(−cC))+o(1), sumando en k como en A238. La cota de [B239](SUFIJO_VISITANTE.md#b239--una-cola-para-blancos-elegidos-por-la-propia-trayectoria) para el máximo inverso en cada ventana, con umbral 2^(LC/2+γk/2), pierde en total a lo sumo (3/2) Cₚ 2^(−LC/64)/(1−2^(−γ/64))+o(1). Aquí Cₚ es la constante de B239, finita para el intervalo de p usado. Elegir C con 2^(LC/4)>42 y suficientemente grande para que todas las pérdidas de visitantes sumen menos de 1/16. La comparación con y_{K₀}+b/3<42uₜ descarta entonces cualquier origen permitido.

La fracción que queda es al menos 1−3/4−1/16−o(1). B240 cuesta o(1) adicional en la capa por la unión de O(h) sucesos de probabilidad o(h⁻³) y el factor O(√M). No hace falta suponer independencia entre rutas ni condicionar primero por los encuentros.

### Margen y prolongación

Para d≤⌊h/1250⌋ restamos los dos relojes de X como en A239. Hasta el final de los M pasos libres la ventaja de Y frente a Zₐ, dividida por h, tiene cota inferior

    (4/11)(0,016−0,0008) − (1/4)·0,023·0,960225 − o(1)
       = 10523/1760000000 − o(1).

El término o(1) incluye los redondeos y el prefijo fijo. X frente a Y y a cada Zₐ retenida termina también con margen lineal, pues gana al menos (2p−1)·0,4885M−o(h) sin llegar a cero. Los treinta pasos iniciales están cubiertos como en A239.

Una vez elegida la palabra buena hasta Hᵤ, tomar los B−Hᵤ bits restantes de X **independientes y equiprobables**, sin nueva condición de peso. La biyección de paridades identifica esta ley con las extensiones uniformes de la clase de t. Dado el pasado, las dos extensiones alternan el siguiente bit de cada sitio. Para cualquier par su incremento de desnivel es cero en ambas extensiones o toma +1 y −1 una vez cada uno. Así el cambio acumulado tiene media condicional de cada incremento nula, incluso para Y frente a Zₐ. Por la cota de diferencias acotadas de B240, salvo o(1) de las extensiones, todos los cambios acumulados son ≤h^(4/5) en magnitud, simultáneamente para O(h) fechas y O(h) comparaciones. La cota es uniforme en la palabra buena elegida y vale también si quedan sólo F+1 bits.

Por tanto los desniveles permanecen positivos hasta la fecha relativa B−s. Las condiciones directas y de visitante sólo usaron bits hasta Hᵤ, salvo las igualdades físicas a pendientes distintas que se retiran a continuación.

## B241 · Ajustar el peso al nuevo plazo y contar representantes

Cada palabra buena completada fija una clase módulo 2ᴮ. La condición ternaria deja (2/3)·2^(h−B)·3^(−r−4)+O(1) representantes. El coeficiente exponencial es pequeño pero positivo,

    1−0,976225−0,015L > 1−0,976225−0,015·79249/50000 = 3/10000000.

Basta para retirar O(h⁴) representantes por clase como en A239. El argumento sólo necesita las fechas relativas hasta B−s para los grupos y hasta Hᵤ−s para los pares directos restantes. Cada posible encuentro a pendientes distintas descarta a lo sumo un representante incluso con fechas independientes.

La cota inferior se obtiene multiplicando una fracción positiva de binom(M,mₕ) por una fracción 1−o(1) de 2^(B−Hᵤ) y por los representantes restantes. El factor de prolongación cancela el cambio de módulo, y Stirling da la potencia de dos y el divisor √h del enunciado.

Para la superior basta la exclusión del visitante con cero impares. Las seis mitades de [C247](UMBRAL_VISITANTE.md#c247--un-techo-impuesto-por-seis-mitades) exigen 64·T^(Hᵤ)(uₜ)≥u_{K₀}. El error aditivo sigue siendo despreciable porque η(L−1)<1. De ahí w_{Hᵤ}(uₜ)≥Hᵤ/L−O(1) y el peso libre es ≥pM−O(1). Como p>1/2, la cola de coeficientes binomiales se acota por un múltiplo constante de su primer término. Con el módulo 2^Hᵤ y la misma condición ternaria resulta la cota superior del mismo orden. La monotonía en bₕ concluye la uniformidad.

Por decrecimiento de H₂ sobre [1/2,1], H₂(p)>H₂(0,6248)>0,9545. La segunda desigualdad equivale a 10000^10000>2^9545·6248^6248·3752^3752. Así E(η)>0,960·0,9545>0,9163.

## A240 · Repartir los bits sobrantes entre las fechas y los índices

Sea v₀≥0 fijo con u+v₀≤9/40000. Para d≤⌊v₀h⌋+F se tiene d≤⌊h/1250⌋ para h grande y

    Hᵤ+d+1 ≤ H+⌊9h/40000⌋+F+1 = B.

Todos los orígenes de estas rutas llegan por tanto **al menos hasta Hᵤ**. Debilitar la condición de los grupos hasta ese plazo común conserva la cota inferior de B241. La superior sólo usó la condición de visitantes y sigue valiendo.

| u | Última ruta con plazo común, tomando v₀ máximo | Plazo común | E(η) aproximado |
|---|---|---|---|
| 0 | ⌊9h/40000⌋+F | H | 0,9166387102 |
| 1/40000 | ⌊h/5000⌋+F | H+⌊h/40000⌋ | 0,9166374620 |
| 9/40000 | F | H+⌊9h/40000⌋ | 0,9166274765 |

Para las ocho rutas desde D fijo basta F=D+7 en la última fila. En cambio, con todas las rutas hasta ⌊h/1250⌋ el menor plazo garantizado en la tabla de B241 es B−⌊h/1250⌋−1=0,975425h+O(1). La prueba no afirma que todas esas rutas lleguen a H. Posteriormente [B242](PUENTE_DESFASE.md) lleva a H las rutas hasta ⌊9h/20000⌋ y amplía por separado el plazo de X frente a Y y Z. Tampoco establece que el reparto sea óptimo ni que los grupos sigan separados para siempre.

## Comprobaciones

El [control aritmético](control_plazo_sesgado.py) usa fracciones para los márgenes y enteros para las comparaciones de potencias. Recorre los 8000 residuos de h=5n en un período de 40000 para los redondeos indicados y calcula con decimales la tabla orientativa.

```sh
python3 -B control_plazo_sesgado.py --extra 7 --cifras 10
```

[Salida](evidencia_plazo_sesgado.txt) · [Axiomas](evidencia_lean_plazo_sesgado.txt). Lean comprueba las identidades de fechas, el paso al plazo común y las comparaciones enteras de márgenes, sesgo y entropía. El razonamiento sobre la ley condicionada, la prolongación y la cuenta asintótica es escrito y usa el cálculo finito externo de C249. La reserva exponencial es asintótica y no proporciona aquí un umbral práctico de h.
