# Ratón, Leonas, Cigarras y Vicuñas · El exponente de los orígenes sin visitante anterior

17 de diciembre de 2026 · C247, B238 y A237 · [Tres grupos](TRES_RAMAS.md) · [Barrera anterior](SALIDA_CRUCE.md) · [Lean](UmbralVisitante.lean) · [Control](evidencia_umbral_visitante.txt)

**Actualización posterior.** [A238](SUFIJO_VISITANTE.md) cierra el intervalo del presupuesto lineal y determina también el factor de raíz cuadrada. [A239](RELOJ_SESGADO.md) prolonga la separación conjunta hasta H y [A240](PLAZO_SESGADO.md) amplía los plazos. Se conserva aquí la primera argumentación.

**Para visitantes con un número sublineal de pasos impares queda determinado el exponente exacto.** Es aproximadamente 0,9166387102. Para el presupuesto lineal r+1 de B233 queda entre 0,9124679359… y 0,9166387102… en el sentido de límites inferior y superior. El resultado cuenta fallos de un procedimiento hasta fechas fijadas. No prueba separación permanente.

## Qué se cuenta

El mapa T en enteros positivos divide el par por dos y envía el impar a (3x+1)/2. Se continúa después de 1. El peso wᵢ(x) cuenta las entradas impares en i pasos desde x. Todos los encuentros admiten fechas independientes, incluida la fecha cero.

Para h=5n tomar los parámetros de [B233](SALIDA_CRUCE.md#enunciado),

    s=⌈2h/125⌉,     H=⌊122(h+5)/125⌋+1,     r=⌊3(h+5)/200⌋+1.

La población está formada por los enteros t con

    16·2ʰ ≤ q=24t+19 < 32·2ʰ,     3^(r+4)∣t,
    z=9t+8=2ˢv,     v impar,     X=3ˢv−1,     2³⁰∣X+2.

Para cualquier índice i poner uᵢ=9i+7, yᵢ=81i+64. Para 0≤d≤s−7 tomar m=3ᵈz/2^(d+7), K_d=64m−1 y L_d=384m−2. Así K₀=z/2−1 y u_{K₀}=9z/2−2. Denotar por R el conjunto de [A231](CRUCE_SIETE.md#a231--eliminar-también-el-relevo), que contiene todo índice impar. Fijar D≥0 entero, y un presupuesto entero 0≤bₕ≤r+1 tal que bₕ/h→β. La divisibilidad ternaria de t **sigue fijada por r**, incluso si bₕ es cero.

Sea Nₕ(bₕ) la cantidad de t en esta población que satisfacen todo lo siguiente para h grande.

1. No se reúnen uₜ e yₜ con ambas fechas ≤H. Para cada d admisible tampoco se reúnen u_{K_d} e y_{K_d} con ambas fechas ≤H−d−1.
2. Para las ocho rutas d=D,…,D+7 las tres uniones de sitios de [A236](TRES_RAMAS.md#a236--conservar-también-la-exclusión-de-visitantes-de-k₀) son disjuntas dos a dos hasta W=⌊0,038h⌋.
3. Si i∈R, i<K₀ y A es uᵢ o yᵢ, no hay igualdad Tʲ(A)=Tᵏ(u_{K₀}) con k≤H−1 y wⱼ(A)≤bₕ. La fecha j no tiene tope.

El tercer punto usa todos los índices de R, incluso los omitidos después por la franja de [B234](RECTANGULO_SIETE.md#b234--elegir-ocho-valoraciones-sin-circularidad). No trasladar la cota superior a un conjunto más pequeño de visitantes sin comprobar la pertenencia del testigo.

Sean L=log₂3, H₂(p)=−p log₂p−(1−p)log₂(1−p) y

    pβ = ((976−1000β)/L + 1000β − 16)/960,
    Eβ = (24 − 15L + 960 H₂(pβ))/1000.

Entonces, tomando los límites por h=5n,

    Eβ ≤ lim inf log₂ Nₕ(bₕ)/h ≤ lim sup log₂ Nₕ(bₕ)/h ≤ E₀.

Las cotas persisten al quitar uno o ambos de los dos primeros requisitos. En efecto la cota superior sólo usa el tercero y la inferior construye los tres a la vez.

## C247 · Un techo impuesto por seis mitades

En [TresRamas.visitante](TresRamas.lean) se demuestra que si x es coprimo con 3 y 64x<u_{K₀}, entonces 2ᵉx=uᵢ para algún 1≤e≤6 e i impar menor que K₀. Es la lista de unidades módulo 9 multiplicadas por dos. El visitante realiza e mitades y consume cero impares. Cada iterado de uₜ es coprimo con 3, por inducción sobre T. Además

    Tᵏ(u_{K₀})=T^(k+1)(uₜ) para k≥1,

porque la primera mitad de u_{K₀} da T²(uₜ). En particular, con x=Tᴴ(uₜ) la tercera condición exige 64x≥u_{K₀}.

Por inducción paso a paso se tiene para n≥0 y u positivo

    2ⁿ(Tⁿ(u)+1) ≤ 3^(wₙ(u)) u + 3ⁿ.

Aquí el exponente del primer tres es wₙ(u). Para un paso adicional se multiplica la cota de Tⁿ(u) por 3/2 en impares y por 1/2 en pares. La contribución al error se acota por el caso de todos los pasos impares. [UmbralVisitante.error y necesario](UmbralVisitante.lean) formalizan la desigualdad y su aplicación.

De ahí 2ᴴu_{K₀}≤64(3^w uₜ+3ᴴ) con w=w_H(uₜ). El término 64·3ᴴ es o(2ᴴu_{K₀}) porque u_{K₀} es de orden 2ʰ y (3/2)ᴴ/2ʰ tiende a cero. El cociente u_{K₀}/uₜ está acotado inferiormente por una constante positiva. Se concluye

    w_H(uₜ) ≥ H/L − O(1).

Los primeros s pasos de uₜ son impares. Desde X se hace un paso par y 29 impares. Quedan M=H−s−30 pasos y su peso debe ser ≥H/L−s−29−O(1), es decir, al menos p₀M−O(1). En efecto M/h→0,960 y p₀=(976/L−16)/960>1/2.

Cada palabra binaria restante determina una clase de t módulo 2ᴴ por [A229](VISITA_SIETE.md#palabras-con-representantes-reales). Antes de cualquier descarte, el número de representantes por palabra es

    (2/3) 2^(h−H) 3^(−r−4) + O(1)

por coprimalidad. El término principal es exponencial porque 1−0,976−0,015L>0. Por otro lado, para peso k la cuenta binomial es ≤2^(M H₂(k/M)), usando que la probabilidad total de ese peso con probabilidad de impar k/M es ≤1. La entropía decrece desde 1/2 hasta 1. Sumando a lo sumo M+1 pesos admisibles quedan ≤2^(M H₂(p₀)+o(h)) palabras. Multiplicar por el número de representantes da el límite superior E₀. Por tanto no es posible exigir la exclusión de visitantes ni siquiera de coste cero en los ≥2^(0,9602h) índices de B237 a la vez.

## B238 · Ajustar la probabilidad de impar al presupuesto

Fijar p estrictamente entre pβ y 0,6306. Los márgenes de abajo aseguran que existe y que p>0,624. Usar una única ley de Bernoulli de parámetro p para los M bits de paridad libres de uₜ. Se conserva el prefijo de treinta bits.

**Separaciones.** La [estimación de C242](SALIDA_CRUCE.md#c242--controlar-en-conjunto-la-salida-de-17) sigue siendo válida cambiando 369/631 por ρ=(1−p)/p. Basta el argumento de la primera llegada a cero, ya que pρ+(1−p)/ρ=1. Para ρ≤47/78 se tiene

    ∑_{j en la lista de C242} ρʲ + 11ρ⁸/(1−ρ⁴) < 1/2.

La lista incluye repeticiones y la comparación extrema es [UmbralVisitante.riesgo](UmbralVisitante.lean). Esto controla uₜ frente a yₜ y todos los K_d. Para los otros cruces de las ocho rutas hasta W la pérdida sigue siendo o(1) por [A236](TRES_RAMAS.md#a236--conservar-también-la-exclusión-de-visitantes-de-k₀). En efecto el descenso medio adverso de un nivel por paso es a lo sumo 2p−1<0,262. Todas las comparaciones se hacen en la misma palabra.

**Altura.** Se puede pedir además para cada s≤i≤H

    wᵢ(uₜ) = s + p(i−s) + O(h^(4/5)),

perdiendo o(1) de masa por el [argumento de malla](VISITA_SIETE.md#altura-del-mismo-origen-y-cuenta). El prefijo fijo modifica el centro en O(1). El producto de pendientes da Tⁱ(uₜ)≥uₜ·3^(wᵢ(uₜ))/2ⁱ. Comparar con el techo (y_{K₀}+1)(3/2)^bₕ de todo visitante anterior. El logaritmo en base dos del cociente está acotado inferiormente por

    s(L−1)+(i−s)(pL−1)−bₕ(L−1)−O(h^(4/5)).

Esta expresión afín, usando el mismo error uniforme, tiene su mínimo en i=H porque pL<1. Allí, dividida por h, tiende a

    0,016(L−1)+0,960(pL−1)−β(L−1) = 0,960 L(p−pβ)>0.

Así ningún visitante con ese presupuesto alcanza los sitios desde s hasta H. Antes de s se aplica [B232](CRUCE_SIETE.md#b232--el-primer-contacto-fuera-de-la-cadena) como en [A232](SALIDA_CRUCE.md#a232--el-primer-destino-conservado). Una visita a u_{K₀} en fecha cero se prolonga un paso y cuesta a lo sumo un impar más. Las fechas positivas se trasladan por la igualdad de C247. Los únicos índices posibles son t, su relevo y K₀. Los dos primeros quedaron fuera de R y el tercero no es anterior.

**Cantidad.** Queda una masa acotada por debajo por una constante positiva. La estimación final del peso limita cada palabra a masa ≤2^(−M H₂(p)+o(h)). Por cada palabra seleccionada se retiran O((1+s)(H+1)²) representantes por las igualdades físicas entre pendientes distintas de B233 y los cruces adicionales de las ocho rutas, como en [B237](TRES_RAMAS.md#b237--de-las-pendientes-a-los-tres-grupos-de-sitios). El coste es polinómico frente a los representantes exponenciales. Se obtiene

    lim inf log₂ Nₕ(bₕ)/h ≥ 0,024 − 0,015 L + 0,960 H₂(p).

Esto vale para cada p fijo del intervalo. Se hace tender p hacia pβ desde arriba después de tomar el límite inferior. No se requiere una estimación uniforme en p en el extremo crítico.

## A237 · Cuándo coinciden los exponentes

Para bₕ=o(h), incluso con bₕ=0, β=0. Las dos expresiones coinciden y

    Nₕ(bₕ) = 2^((E₀+o(1))h),    E₀≈0,9166387102.

Para bₕ=r+1 el límite inferior es ≥E(0,015)≈0,9124679359. La cota superior sigue siendo E₀. En particular, para todo h=5n suficientemente grande el número queda entre 2^(0,9124h) y 2^(0,9167h). Este argumento dejaba abierto el exponente exacto con presupuesto lineal, determinado después en [A238](SUFIJO_VISITANTE.md). La separación simultánea de los tres grupos hasta H bajo esa exclusión de visitantes se obtiene en [A239](RELOJ_SESGADO.md).

**Control de las constantes.** Por las potencias enteras de [UmbralVisitante.limites](UmbralVisitante.lean),

    1,5849 < L < 1,585,
    0,62475 < p₀ ≤ pβ ≤ p(0,015) < 0,6306 < 1/L,
    H₂(0,6306) > 4751/5000,     H₂(0,62475) < 7637/8000.

La monotonía de pβ se sigue de L>1. Para las entropías se elimina el logaritmo y se comparan potencias de enteros. Con los extremos de L estas desigualdades dan 0,912417<Eβ≤E₀<0,9166665. Los decimales más largos de E se incluyen para lectura.

### Cómo aplicar el control de C247 a preimágenes con impares

Conviene conectar el test de seis mitades con [las antepasadas ordenadas de Vicuñas](../revision20261210/ANTEPASADAS_ORDENADAS.md#un-intervalo-corto-para-el-primer-origen). Fijar un solo sitio x de la trayectoria de u_{K₀}, siempre coprimo con 3. Sea a cualquier origen que llega a x con ≤bₕ impares. Si a es múltiplo de tres, se avanza por sus mitades hasta el primer impar y se toma el paso impar. Se obtiene en su propio camino una unidad u con 2u≤3a+1. Si a ya es unidad basta u=a.

Si 96a+32<u_{K₀}, entonces 64u<u_{K₀}. El test construye un visitante de índice impar en R con coste a lo sumo el de a. Se hacen las mitades que llevan a u y se continúa por el sufijo ya conocido. [UmbralVisitante.antecedente](UmbralVisitante.lean) comprueba este traslado, incluso para a múltiplo de tres. La prueba del techo de C247 se puede leer como el caso particular que toma el propio blanco y usa 64 en lugar de 96.

Para decidir qué sitios examinar primero, llamar M al [máximo de ganancia inversa](../revision20261210/MAXIMO_INVERSO_POR_GRADOS.md) de x con el presupuesto bₕ. El mínimo a₁ sobre **todos** los orígenes cumple x/M−bₕ/3≤a₁≤x/M. Se obtienen dos filtros inmediatos.

- Si 96x/M+32<u_{K₀}, aplicar el traslado a a₁ garantiza entrada.
- Si x/M−bₕ/3>y_{K₀}, todo visitante permitido sería menor que a₁ y queda excluido.

Entre ambos umbrales hay que comprobar los restos y el tamaño de cada candidato. El [control de sufijos](SUFIJO_VISITANTE.md) estudia M a lo largo de los sitios de una misma trayectoria con la ley del prefijo ya condicionada. La distribución de M en residuos ternarios uniformes no basta para esa tarea.

## Evidencia

[Lean](evidencia_lean_umbral_visitante.txt) comprueba que los iterados siguen siendo unidades módulo tres, el error aditivo, la condición de altura necesaria, el traslado de una antepasada a un visitante admisible, el margen de probabilidad y las comparaciones enteras de logaritmos y entropías. Usa también [TresRamas.visitante](TresRamas.lean). El paso a familias asintóticas y la identificación del exponente son pruebas escritas. El [control independiente](control_umbral_visitante.py) recorre todos los representantes de longitud a lo sumo 16, contrasta el traslado con búsquedas directas de la menor antepasada, recompone las 28 entradas del prefijo y evalúa los márgenes con enteros y fracciones. [Resultados](evidencia_umbral_visitante.txt).

    python3 -B control_umbral_visitante.py --tope 16 --cifras 10 --radio 1024 --coste 8
    python3 -B preparar_relevo.py --salida "$D/lean" UmbralVisitante
    (cd "$D/lean" && export LEAN_PATH=. && while read -r n; do lean -o "$n.olean" "$n.lean" || exit 1; done < orden.txt)
