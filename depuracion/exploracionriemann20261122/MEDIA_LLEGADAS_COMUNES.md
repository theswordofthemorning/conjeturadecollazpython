# Perdices. Qué mide el promedio de llegadas a un destino

Una hipotética fuga cuyos impares creciesen como el cuadrado de su índice podría tener la suma de recíprocos acotada por Pandas. Pero exigiría que el **número medio de llegadas paradójicas al mismo destino creciera sin límite**. Cada llegada parte de una potencia de dos por un impar anterior de la misma órbita y llega con un coeficiente menor que uno. Una cota media finita en esa órbita descartaría el crecimiento cuadrático. Falta demostrar una cota media de ese tipo.

Use el mapa T, los impares oᵣ desde r=0, los destinos y_q=T(o_(q−1)) desde q=1 y el conteo M_q de [llegadas comunes](LLEGADAS_COMUNES.md). Toda la ficha se refiere a **una trayectoria positiva inyectiva fija**. M_q se obtiene de un prefijo finito, por comparaciones enteras. Valen las igualdades en los reales extendidos

    liminf_(Q→∞) (1/Q) Σ_(1≤q≤Q) M_q
       = Σ_(r≥0) cᵣ
       = Σ_(i≥0) (i+1)·log₂(1+1/(3oᵢ)).

Si la suma diverge, el promedio tiende a infinito para **todos** los Q. Si es finita, el promedio alcanza el valor indicado en el límite por los denominadores de las fracciones continuas de log₂3. Queda abierta aquí la existencia de un límite ordinario en el caso de suma finita.

## Demostración

Denote A(r,q)=1 si el origen impar oᵣ cuenta para y_q y cero en los demás casos, incluidos r≥q. Para r fijo, la [ley del arco](LLEGADAS_COMUNES.md#los-intervalos-que-se-pueden-superponer) da Q⁻¹Σ_(q≤Q) A(r,q)→cᵣ. Retener los primeros R orígenes da un límite inferior ≥Σ_(r<R)cᵣ para cada R. Esto demuestra la afirmación de divergencia.

Para la otra dirección tome Q denominador de un convergente p/Q de α=log₂3. Los puntos de partes fraccionarias de −hα con 0≤h<Q están separados en el círculo por más de 1/(2Q), salvo los casos iniciales que se pueden omitir. En efecto, si p′/Q′ es el convergente anterior, para 0<h<Q se tiene ||hα||≥|Q′α−p′|. Para ver esta propiedad, escriba (a,h) en la base unimodular (p,Q),(p′,Q′). Si los dos coeficientes son no nulos, tienen signos opuestos porque 0<h<Q. Las dos contribuciones al error a−hα tienen entonces el mismo signo, pues los convergentes están en lados opuestos de α. Si el coeficiente de (p,Q) es cero, queda un múltiplo del error anterior. El otro coeficiente nunca puede ser cero. A su vez, la identidad del determinante da 1=Q·|Q′α−p′|+Q′·|Qα−p|<(Q+Q′)|Q′α−p′|.

Para r≥1, en las llegadas con q≤Q, el grado h=q−r pertenece a [1,Q−1]. Para contar debe satisfacer 0<δₕ<cᵣ. Contando desde el punto 0 con esa separación mínima, caben a lo sumo 2Qcᵣ puntos en (0,cᵣ). Al dividir por Q, la contribución de r queda dominada por 2cᵣ. El r=0 se trata como una fila fija. Si la serie Σ cᵣ converge, se pueden pasar al límite las primeras R filas y mayorar la cola uniformemente por 2Σ_(r≥R)cᵣ. Esto prueba la igualdad a lo largo de los denominadores y, junto con la cota inferior para cualquier Q, identifica el liminf. La segunda igualdad del enunciado es una suma de términos positivos: el coste del impar oᵢ aparece en las i+1 colas que empiezan antes o en él.

Como 1/(4oᵢ ln 2) ≤ log₂(1+1/(3oᵢ)) ≤ 1/(3oᵢ ln 2), la finitud equivale a la de **Σ(i+1)/oᵢ**. Cuando oᵢ≤A(i+1)² para todo i grande, cada término es al menos una constante positiva por 1/(i+1). Pandas controla Σ1/oᵢ. El peso adicional i+1 procede de contar a cuántos orígenes beneficia una misma corrección.

## El mismo criterio en el reloj ordinario del atajo

También se puede usar la suma **Σ_(j≥0)(j+1)/xⱼ** en todos los pasos físicos, donde xⱼ=Tʲ(n). Si oᵢ=x_(tᵢ) y han ocurrido i impares, la identidad de Pandas da 2^(tᵢ)·oᵢ≤(19/16)n·3ⁱ. Por tanto i≤tᵢ≤iα+log₂(19n/16). Los pasos entre la salida impar anterior y oᵢ, incluyendo oᵢ, tienen valores 2ᵃoᵢ,…,2oᵢ,oᵢ. En ese bloque la suma física ponderada está entre (tᵢ+1)/oᵢ y 2(tᵢ+1)/oᵢ. En el primer bloque se incluyen las posibles mitades iniciales. Sumando los bloques queda probada la equivalencia de finitud con Σ(i+1)/oᵢ, y por tanto con una media inferior finita de M_q.

En particular, el escenario xⱼ≤A(j+1)² desde algún paso **en el reloj físico** obligaría igualmente a que el promedio de llegadas creciera sin límite. Lo mismo ocurriría con una cota de la forma A(j+1)² ln(j+2), por divergencia de la serie armónica logarítmica. El cuadrado expresa una envolvente superior de los tamaños, permitiendo todas las oscilaciones de la órbita.

## Una cota finita para el ejemplo cuadrático

Sea Q un denominador convergente y 1≤R≤Q. Para r<R y q≥R, la amplitud efectiva del arco es al menos cᵣ,ᴿ=Σ_(r≤i<R)wᵢ. En Q fechas consecutivas la rotación visita un arco de longitud c al menos Qc−3 veces. Se compara con la rejilla de los Q puntos de paso p/Q: cada desplazamiento de índice 1,…,Q difiere en menos de 1/Q en el círculo. Qc−3 es el conteo tras quitar una banda de 1/Q en cada extremo y redondear.

Por origen se pueden descontar los q<R y las fechas en que y_q≤oᵣ. Hay a lo sumo oᵣ de estas últimas porque todos los destinos son enteros positivos distintos. Si y_q>oᵣ y se pasó el test del arco, la potencia k no puede ser negativa: el cociente y_q/(2ᵏoᵣ) es menor que 19/16. Por tanto,

    (1/Q) Σ_(q≤Q) M_q ≥ Σ_(i<R)(i+1)wᵢ − [R(R+2)+Σ_(r<R)oᵣ]/Q.

Aquí q empieza en 1. La fórmula admite un extremo derecho negativo. Si oᵢ≤A(i+1)², aumentando A para cubrir cualquier prefijo, tome R=⌊Q^(1/3)⌋. Se obtiene, en estos plazos concretos,

    (1/Q) Σ_(q≤Q) M_q ≥ (ln Q)/(12A ln 2) − O_A(1).

El error queda acotado porque R³≤Q y Σ_(i<R)(i+1)²≤R³. Para la parte principal se usa Σ_(i<R)1/(i+1)≥ln(R+1)≥(ln Q)/3.

## Si el plazo es arbitrario

Una versión por bloques permite estimar cada Q grande. Tome cualquier denominador convergente D≤Q y conserve R≤Q. En cada bloque completo de D fechas la cuenta de un arco de longitud c es ≥Dc−3 por la misma rejilla. Al omitir el último bloque incompleto y descontar las fechas iniciales y los destinos bajos resulta

    (1/Q) Σ_(q≤Q) M_q ≥ (1−D/Q) Σ_(i<R)(i+1)wᵢ
                         − 3R/D − [R(R−1)+Σ_(r<R)oᵣ]/Q.

Si oᵢ≤A(i+1)², elija el mayor denominador D≤Q/ln Q y R=min(D,⌊Q^(1/3)⌋). Los dos errores restados están acotados en función de A. Si P/D es el convergente y D′ el siguiente denominador, se tiene |D ln 3−P ln 2|<ln 2/D′. Por otro lado, 3ᴰ y 2ᴾ son enteros distintos con máximo ≤2·3ᴰ, de modo que el valor absoluto del logaritmo de su cociente es ≥1/(2·3ᴰ). Por tanto D′≤2·3ᴰ ln 2. Como D′>Q/ln Q, se deduce ln(R+1)≥ln ln Q−O(1). Para **todo** Q grande se obtiene la cota inferior

    (1/Q) Σ_(q≤Q) M_q ≥ (ln ln Q)/(4A ln 2) − O_A(1).

Ocelotas ya cotejó en el original la proposición de Rhin para logaritmos de 2 y 3. Incorporando esa estimación externa, |D ln 3−P ln 2|≥max(P,D)^(−13,3) para max(P,D)≥2, y D′≤constante·D^13,3. Para todo Q grande se obtiene ln(R+1) ≥ (ln Q−ln ln Q)/13,3 − O(1). En particular,

    liminf_(Q→∞) [Σ_(q≤Q) M_q]/[Q ln Q] ≥ 1/(53,2·A·ln 2).

La ecuación (8) del mismo artículo permite 30,464 en lugar de 53,2 en este liminf, usando su exponente asintótico 7,616 y un umbral que no calculamos. Las cotas en plazos convergentes y el doble logaritmo en todos los plazos se dedujeron arriba sin usar Rhin. [Original de Rhin, p. 160](https://doi.org/10.1007/978-1-4757-4267-1_11) · [Cotejo local de (7) y (8)](../cst20260930/revision_rozier_20261016/REVISION.md#3-rhin-frente-a-lmn-comprobación-y-corrección-de-la-explicación).

## Hasta dónde llega

Para excluir el escenario cuadrático bastaría encontrar, en toda posible fuga, una sucesión de plazos crecientes con medias acotadas. Excluir todas las fugas por esta vía requiere más: una fuga suficientemente rápida es compatible con una media finita y con picos arbitrariamente altos. Los [cuatro caminos a 4616](LLEGADAS_COMUNES.md) prueban una multiplicidad finita concreta en una órbita que sí termina.

La aplicación del límite inferior, la separación de los convergentes y la cota logarítmica tienen prueba escrita. El [cotejo de los conteos y de la cota finita](cotejar_llegadas_comunes.py) opera sobre trayectos ordinarios, y los [lemas Lean](LlegadasComunes.lean) cubren las mitades, la elección simultánea de intervalos, el paso a escalas, la suma triangular finita y el ejemplo físico. [Evidencia](evidencia_llegadas_comunes.txt).

La [oscilación dentro de un bloque](FRANJAS_CUADRATICAS.md) impone una segunda exigencia a la misma hipótesis cuadrática. La cota sobre su media de llegadas sigue abierta.
