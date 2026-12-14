# Una lista por familia para buscar la igualdad identitaria

[Plazo exacto del menor](RELOJ_MENOR.md) · [Ventana de encuentros](VENTANA_FAMILIAS.md) · [Criba](lista_familias.py) · [Resultado por fila](evidencia_lista_familias.txt)

**Basta elegir una fila y conectar su lista.** Cada lista es computable, infinita y de proporción tendente a cero incluso en intervalos trasladados. Ninguna contiene una progresión aritmética infinita. La equivalencia con Collatz deja pendiente una afirmación sobre **cada** miembro de una lista.

## Qué conservar

Usar T(n)=n/2 para pares y (3n+1)/2 para impares. Fijar r entre 1 y 96 y J=68. Para cada m=r+96k con k≥1 tomar h(m)=⌊log₂ m⌋. Si se encuentra

    a=r+96l,   0≤l<k,   0≤i≤h(m),   0≤j≤J,   Tⁱ(m)=Tʲ(a),

tachar m. Conservar los demás en Eᵣ. Se puede calcular un miembro sin cerrar su órbita. Por ejemplo, bastaría recorrer h(m)+1 sitios e invertir a lo sumo J pasos en cada uno.

Para una sola fila elegida de antemano, son equivalentes

1. Todos los positivos llegan a 1.
2. Cada m de Eᵣ se reúne con algún menor de su fila, con j≤68 e i libre.
3. Al ordenar {r}∪Eᵣ, cada par de miembros consecutivos se reúne con ambos relojes libres.

De 1 a 2 se aplica el [plazo del menor](RELOJ_MENOR.md). Desde 2, cualquier m de la fila salvo el primero tiene un menor, bien por la criba, bien por 2. La inducción fuerte lo une a r. Desde 3, los conservados se unen a r por transitividad y los tachados por inducción. El [mapa](MAPA_FAMILIAS.md#los-96-visitantes-de-un-mismo-sitio) permite pasar de una sola fila a todos los positivos. Por último 1 implica 3. El [criterio en Lean](RelojMenor.lean) verifica 1⇔2 para toda función de plazo del mayor, suponiendo la cobertura del mapa y la suficiencia de J. El programa de [plazos](reloj_menor.py) certifica ésta en cada fila con Jᵣ≤68. Ampliar el presupuesto conserva todo testigo.

## Cuántos quedan

Sea α=log₃ 2, δ=−α log₂ α−(1−α)log₂(1−α)=0,9499555271… y f(h)=2^((δ−1)h)/(h+1)^(3/2). Para M entero grande, todo intervalo I de M positivos consecutivos satisface

    # (Eᵣ ∩ I) ≤ C M^δ / (1+log M)^(3/2).                       (1)

Para I=[1,M] o [M,2M) también hay una cota inferior del mismo orden. Las constantes son uniformes en las 96 filas. En (1) es importante poder desplazar el intervalo sin alterar C.

Más generalmente, fijar un entero J≥35 y un entero b≥0. Si se cambia el plazo del mayor a ⌊log₂ m⌋+b y se usa J en la criba, siguen valiendo las mismas cotas, con constantes que pueden depender de J,b. La equivalencia 1⇔2 pide además J≥Jᵣ. En particular, por grande que sea un margen fijo b, quedan infinitos casos. El límite de 35 en esta cuenta se usa para la cota superior.

### Plazo común en un intervalo

Escribamos N(I,h,J) para la cuenta en una fila con el mismo plazo h para todos los mayores, omitiendo la cabecera r. Para M≥2^(h−b) y h grande se cumple, uniformemente en la posición,

    c M f(h) ≤ N(I,h,J) ≤ C M f(h).                              (2)

**Cota superior.** La [cuenta de palabras sin cruce](VENTANA_FAMILIAS.md#cota-superior-para-todas-las-filas) descarta con j≤35 a todo m cuya pendiente directa baje de 2^(−40), salvo m≤2⁴⁰(h+1) y los múltiplos de 2ʰ. Dentro de I estas excepciones aportan O(h+M/2ʰ+1). Cada palabra de h paridades cubre a lo sumo M/2ʰ+1 enteros en I. Con O(2ʰ f(h)) palabras restantes se obtiene la cota. El factor 2ᵇ se absorbe en la constante.

**Preparación de la cota inferior.** Buscamos un comienzo fijo que evite toda reunión corta y eleve el valor tanto como haga falta. Elegir L fijo con 2^(L−b)≥4·3^(J+1). Poner R=2ᴸ·2(3/2)ᴶ. Afirmamos que hay t≥5 y una clase de m módulo

    2ᵗ 3^(J+1)

incluida en la fila tal que, para todos sus m suficientemente grandes, no se da la reunión con i≤t, j≤J y la pendiente de Tᵗ sobre la clase es >R.

Para justificarlo, usar la [construcción simultánea](VENTANA_FAMILIAS.md#sitios-donde-sólo-se-llega-tarde-desde-un-origen-pequeño) con K fijo arbitrariamente grande, 4K>64R, y h inicial igual a 5. El [lema inverso](BARRERA_INVERSA.md#descontar-todos-los-caminos-que-llegan-demasiado-pronto) admite aumentar K antes de elegir el resto de constantes. Al crecer el techo X, hay orígenes m arbitrariamente grandes en nuestra fila con

    y=Tᵘ(m)≥X,   εX<m≤X/(4K),   5<u≤5+D,   H_F(m)>u.

El reloj del menor en H_F es libre. Poner t=u+5. Elegir una subsucesión infinita con u y la clase módulo 2ᵗ3^(J+1) fijos. Esos cinco bits adicionales conservan la pertenencia del visitante a su fila al levantar los orígenes.

Para i≤u, Tⁱ(m) es afín en el índice de la clase. Su incremento es múltiplo de 32·3^(J+1). Cada palabra inversa de largo j≤J es legal en toda la clase o en ninguna. Cuando es legal el candidato a es afín y su incremento es múltiplo de 96, pues se divide a lo sumo J veces por tres. La condición a<m de cada candidato tiene un valor de verdad eventual fijo. Para los candidatos de la fila es falsa en la subsucesión por H_F(m)>u. Como hay sólo un número finito de palabras, sigue siendo falsa para todo m suficientemente grande de la clase.

La parte aditiva de Tᵘ en la clase es constante y Tᵘ(m)≥4Km a lo largo de la subsucesión. Su pendiente es ≥4K. En los cinco pasos siguientes ésta puede disminuir por un factor de 32 como máximo. Por tanto la pendiente sigue siendo >R y tampoco en esos pasos hay encuentro, pues Tʲ(a)≤(3/2)ʲ(a+1)−1 para a<m, j≤J.

**Prolongación.** Para h>t+L elegir las h−t−L paridades siguientes con todas las pendientes parciales ≥1. Sea d=h−t−L. Hay al menos c₀·2^(δd)/(d+1)^(3/2) elecciones. En efecto, por Stirling hay al menos c₀·2^(δd)/√(d+1) palabras con ⌈αd⌉ unos. Una rotación después del mínimo parcial del logaritmo de la pendiente conserva todos los prefijos no negativos. Cada palabra obtenida tiene a lo sumo d originales. Durante estas d salidas se conserva Tⁱ(m)≥Rm. En los L pasos restantes, con cualquier paridad, el valor es al menos Rm/2ᴸ. No lo puede alcanzar un a<m en j≤J.

Cada elección de las d paridades fija un resto binario módulo 2^(h−L) coherente con el comienzo, y se conserva la clase ternaria módulo 3^(J+1). Son clases disjuntas. Por la elección de L, su módulo combinado es ≤M/4. Para M grande, incluso tras descartar un segmento inicial fijo, cada una contiene al menos M/(2·2^(h−L)3^(J+1)) miembros de I. Multiplicar por la cuenta de palabras da la cota inferior de (2), pues t,L,J son fijos.

### Volver al reloj individual

Para los m≥M del intervalo I usar en la cota superior h=⌊log₂ M⌋, inferior o igual al plazo real. Para los m<M sumar las cotas superiores sobre los bloques [2ᵏ,2^(k+1)), cada uno con h=k. Esta suma es O(M^δ/(1+log M)^(3/2)) por crecimiento geométrico de los últimos términos. Para la cota inferior en [M,2M) usar el plazo común ⌊log₂ M⌋+b+1 en (2) con margen b+1. En [1,M] basta un bloque diádico completo de longitud comparable a M. Esto prueba (1) y las cotas inferiores anunciadas.

Una progresión aritmética infinita de paso fijo aportaría una cantidad proporcional a M, incompatible con (1). Incluso los tramos finitos de una progresión de paso dado contenidos íntegros en la lista tienen longitud acotada en función del paso. La lista sigue siendo infinita.

## Qué aporta esperar un paso más al menor

Para cada J≥35 se puede retirar una [proporción positiva de los pendientes](UN_PASO_MAS.md) al conceder J+1 en lugar de J. En la fila 27 esto incluye el paso de 64 a 65. La espera adicional puede evitarse al dejar libre el reloj del mayor si éste llega al 1. Seguir aumentando J sin control uniforme de las proporciones deja abierta la reducción individual.

## Datos y alcance

Con J=68 y b=0 hasta 262144 se retienen **88051 de 262048** mayores. Al liberar por completo el reloj del menor subsisten 87852. Para la familia 27 son 1847 y 1840 de 2730. Los 96 primeros miembros se excluyen. El [cálculo](lista_familias.py) ordena primero por menor tiempo de visita a cada sitio y coteja los conjuntos a J=68 recorriendo los orígenes en orden inverso. El reloj libre se comprueba cerrando las órbitas hasta el ciclo. [Salida por familia](evidencia_lista_familias.txt). Estas mediciones son finitas. El recuento asintótico tiene prueba escrita y deja pendiente probar 2 o 3 para una fila completa.

```sh
python3 -B lista_familias.py --hasta 262144 --menor 68 --tope 600
```
