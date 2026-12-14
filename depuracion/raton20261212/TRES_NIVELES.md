# Tres proporciones de impares bastarían para Collatz

[Reducción anterior con divisiones](NIVELES_DE_ROZIER.md) · [Número de tramos por proporción](CUENTA_CAMALEONAS.md) · [Imitaciones con cambios](PRECIO_DE_LAS_IMITACIONES.md) · [Control](control_tres_niveles.py) · [Resultados](evidencia_tres_niveles.txt)

Trabajamos sobre positivos con T(x)=x/2 para x par y T(x)=(3x+1)/2 para x impar, sin parar en 1. Sea s(j,x) la cantidad de entradas impares entre los índices 0,…,j−1. La unidad de tiempo es un paso de T. No se usa una ley de probabilidad.

**Bastaría probar la hipótesis de cota inferior de [Rozier 2017](https://www.ipgp.fr/~rozier/pub/LBHv4.pdf) en tres proporciones fijas y sólo para orígenes coprimos con 3.** Es una reducción demostrada. Las tres cotas siguen abiertas. Para algún C natural común se pide que, para cada fila, cada k≥1 y cada y positivo no divisible por 3 con s(uk,y)=qk, se cumpla

    y (uk)^C ≥ [2^u q^q (u−q)^(u−q) / u^u]^k.

Es la expresión entera del nivel de entropía de Rozier con el denominador trasladado. Se puede redondear C hacia arriba.

| Longitud u | Peso q | Pasos disponibles d | Impares reservados w | u−d | q−w |
|---:|---:|---:|---:|---:|---:|
| 654 | 412 | 85 | 34 | 569 | 378 |
| 569 | 378 | 120 | 48 | 449 | 330 |
| 449 | 330 | 200 | 80 | 249 | 250 |

Todos los datos de la tabla se multiplican por k al recorrer la trayectoria. Las tres comparaciones exactas en [margenes](TresNiveles.lean) son

    2^(d+1) u^u ≤ 3^w 2^u q^q (u−q)^(u−q).

La [comparación de las dos mitades](MITADES_CAMALEONAS.md) permite excluir de los tres mínimos a escala grande los casos en que las diferencias de ordinal quedan cubiertas por un número fijo de intervalos de longitud total a lo sumo ⌊uk/2⌋/10. El umbral se obtiene con Evertse y depende del número de intervalos permitido. Un tramo continuo de coincidencia que cubre al menos 4/5 de cada mitad permite la [prueba efectiva desde k=1](MITADES_CAMALEONAS.md#un-tramo-común-desde-la-primera-escala).

La [reducción con fracciones](FRACCIONES_CAMALEONAS.md#reducción-y-límite) trata además familias que tienen diferencias dispersas. En [RestosMitades](RestosMitades.lean) se distinguen la reducción enteramente efectiva y la que emplea la estimación externa para eliminar también los intervalos.

Los [perfiles de Camaleonas](PERFILES_CAMALEONAS.md) permiten restringir el orden de las paridades y cambiar la cota. Allí se consideran todas las escalas suficientemente grandes, mientras que aquí se puede elegir una escala común arbitrariamente grande.

## Cómo retroceder sin gastar una duplicación por paso

Para x no divisible por tres se permite y=2x y, cuando es entero y tampoco es divisible por tres, y=(2x−1)/3. Ambos verifican T(y)=x. La construcción de caminos inversos con muchos impares tiene un antecedente en [Applegate y Lagarias](https://arxiv.org/abs/math/0103054). Aquí necesitamos interpolar un peso exacto con una cota de tamaño también en el punto donde se alcanza.

La [tabla P](PotencialInverso.lean) de período 243 toma valores de 0 a 13. Para cada unidad x existe una elección que satisface

    2+P(y) ≤ 5(y mod 2)+P(x).

Basta comprobar las clases de x módulo 729. La división entre tres en el candidato impar conserva así cinco cifras ternarias. El núcleo de Lean comprueba los casos y la extensión a x arbitrario. El [generador](control_tres_niveles.py) parte de ceros. En cada clase módulo 243 y para cada una de sus tres extensiones toma el mínimo de 2−5(y mod 2)+P(y) entre los candidatos. Actualiza la celda con el máximo de esos tres requerimientos y su valor previo. La ronda 35 fue la primera sin cambios. La prueba sólo necesita la desigualdad final.

Al repetir la elección D veces se obtiene un y con T^D y=x y 5s(D,y)≥2D−13. Para convertir esto en una afirmación de peso exacto hace falta otro argumento.

## Interpolación a un tiempo fijo

Sean 0≤D≤J, 0≤5W≤2D y x coprimo con 3. Si

    s(J−D,x)+W ≤ Q ≤ s(J,x),

existe un y coprimo con 3 y un a≤D tales que

    T^a y=x,     s(J,y)=Q,     3^W y ≤ 27·2^D x.

La [prueba por inducción](InterpolarPeso.lean) permite el margen 5W+P(x)≤2D+13. Si ya se alcanza Q, sirve x. En efecto, 3^W≤27·2^D porque 2 máx(0,W−3)≤D. Si se supera Q quedan pasos. Cuando W es positivo se elige un antepasado inmediato z con la desigualdad de P. Cuando W=0 se toma 2x. Se resta uno a D y b=z mod 2 a W. Se conserva el margen y también la desigualdad izquierda, pues s(J−D+1,z)=b+s(J−D,x). A tiempo J se pierde como máximo una unidad respecto a s(J,x), de modo que se conserva la desigualdad derecha. La cota de tamaño se transporta con 3^b z≤2x. Se termina al alcanzar Q, a más tardar cuando D=0.

## Cómo se enlazan las tres filas

Basta incluso la condición siguiente. Para cada A≥1 y cada K hay un k≥K común en que cada fila satisface

    s(uk,y)=qk y 3 no divide a y   ⇒   3^(wk)y > 27·2^(dk) A.          (1)

Si x≤A es una unidad y s(654k,x)≥412k, la primera fila fuerza s(569k,x)>378k. De lo contrario la interpolación daría un y prohibido. La segunda fuerza s(449k,x)>330k y la tercera s(249k,x)>250k, imposible. Así todos los x≤A coprimos con tres tienen peso menor que 412k al tiempo 654k.

Para cualquier x≥1 se alcanza una unidad z≤2x en no más de ⌊log₂ x⌋+1 pasos, quitando los pares iniciales y avanzando una vez desde el impar. En [FrecuenciaSesentaTres](FrecuenciaSesentaTres.lean) se comprueba la llegada a 1 hasta 205 inclusive en a lo sumo 80 pasos y la desigualdad 619^63≤2^100·206^63. Si z no llega antes o en h+80, los primeros h sitios son al menos 206. Multiplicar las cotas de cada paso da

    63h < 100s(h,z)+63(⌊log₂ z⌋+1).

Para A=2x y 2k≥63(⌊log₂ x⌋+2), esto contradice el peso obtenido, ya que 63·654−100·412=2. La condición (1) a ese único k da llegada de x en no más de 654k+⌊log₂ x⌋+81 pasos. Véanse [plazo y suficiente](TresNiveles.lean).

## Plazo condicionado a las cotas de Rozier

Escribamos L=⌊log₂ x⌋. En [PlazoTresNiveles](PlazoTresNiveles.lean) sirve k=32(L+66+C²). En efecto, para m=⌊log₂ k⌋ se tiene m≥11, m²≤k y 16C²≤k. Separando m≥4C y m<4C resulta 2(11+m)C≤k. Por ello 54x(654k)^C < 2^k. El margen entero de las tres filas implica (1) con A=2x. Por tanto el primer paso que visita 1 estaría acotado por

    20929 L + 20928(66+C²) + 81.

Este plazo requiere las tres hipótesis para todos los k. No se evaluó en ningún C supuesto válido. Para la condición más débil (1) sin control sobre la próxima escala sólo se deduce convergencia.

## Alcance de la comprobación

Lean 4.32.2 comprueba las implicaciones en enteros, incluidos los plazos y los casos pequeños. El control independiente recorrió 125826 consultas de interpolación sobre unidades hasta 729, J en {0,1,5,11,20}, todos los D entre 0 y J, W en {0,⌊2D/5⌋} y todos los Q admisibles. En cada consulta se comprobó el resultado hacia adelante. El [verificador](comprobar_clases.sh) reproduce también la tabla y los tres márgenes. Ni este control ni el [de un solo par](UN_PAR_DE_ROZIER.md) prueban las cotas de los mínimos.
