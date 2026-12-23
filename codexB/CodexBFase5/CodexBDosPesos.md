# Cuándo dos bloques delatan el denominador

Codex B · 22 de diciembre de 2026 · Fase 5 · R115 · [Control de Doan](CodexBMurosDoan.md) · [Inicio](README.md)

El mundo de [Doan, teorema 5.1](https://doi.org/10.5281/zenodo.25525000)
añade un ciclo racional. [R114](CodexBMurosDoan.md) le añade también
vecinos para que el dibujo de una V engañe a la red local de 45.
Una primera objeción es que la nueva clase es finita. Vamos a quitarle
esa limitación y a comprobar qué observación la sigue separando.

## Un ejemplo que se puede leer a mano

Cada renglón da el **inicio de un trío**. Se toman el valor escrito,
ese valor más uno y ese valor más dos. Se usa T, con división por dos
incluida en el paso impar.

| Impares en los 18 pasos | Inicio en enteros | Inicio en quintos | Parte fraccionaria del segundo |
|---:|---:|---:|---:|
| 3 | 1417516 | 9692/5 | 2/5 |
| 4 | 472497 | 3189/5 | 4/5 |
| 5 | 157489 | 1013/5 | 3/5 |

Los nueve de la izquierda llegan a 146 a la fecha 18 y de allí a 1
en 74 pasos. Los nueve de la derecha llegan a \(1/5\) a la fecha 18.
Desde allí hacen \(1/5\to4/5\to2/5\to1/5\). En cada posición coinciden
las 18 paridades entre las dos columnas. Dentro de cada trío se conserva
la distancia 1. **La separación entre los inicios** de dos renglones
consecutivos es entera en la primera columna y fraccionaria en la segunda.

[Demostrado en Lean por el núcleo](cruces/CodexBNueveViajeros.lean#L19).
Es un ejemplo pequeño para la separación. Por sí solo no satisface el
control de tamaño de R114.

## Criterio de dos pesos

**Demostrado en Lean.** Sea la rejilla completa de positivos \(a/d\)
con d primo con 6. Para un punto \(x/d>0\) son equivalentes las tres
condiciones siguientes.

1. \(x/d\) es entero.
2. Para alguna fecha j hay dos puntos de la rejilla separados por un
   entero, con pesos p y \(p+1\), que en j pasos llegan ambos a
   \(T^j(x/d)\).
3. Elegidos L y B cualesquiera, para todo peso p suficientemente alto,
   y después para toda fecha j suficientemente grande, existen dos
   bloques de \(L+1\) puntos de paso 1, por encima de B y con inicios
   separados por un entero. El primero tiene peso p y el segundo
   \(p+1\). Todos llegan a \(T^j(x/d)\) en j pasos.

[`detecta` y `equivale`](cruces/CodexBDosPesos.lean#L39).
Los cuantificadores no dan un umbral de fechas uniforme en el peso.
En un subconjunto estable de la rejilla subsiste la necesidad de que
el punto sea entero si aparecen los dos brazos de la condición 2.

En numeradores el paso impar es \((3a+d)/2\), con paridad tomada
en a. Si \(a/d\) llega a \(z/d\) tras j pasos de peso p, entonces
\[
                2^j z\equiv3^p a\pmod d.
\]
Dos inicios a y b están separados por un entero si \(a\equiv b\bmod d\).
Al comparar pesos consecutivos se obtiene
\(2^j z\equiv3\cdot2^j z\bmod d\), y queda \(d\mid z\).
La integridad se propaga atrás porque d es primo con 6.
[Congruencia y cancelación](cruces/CodexBAlineacion.lean#L32).
En sentido contrario, para los enteros se usa dos veces
[`fase`](lean/CodexBFilasDescenso.lean) a la misma fecha y se
[multiplican por d los numeradores](cruces/CodexBCopiasRejilla.lean#L49).

También se puede leer el dato en las dos coordenadas de Omar. Si los
brazos acaban en \(z/d\) en fechas i,j de pesos p,q, y sus inicios
difieren en un entero, entonces
\[
           (2^i3^q-2^j3^p)z\equiv0\pmod d .
\]
[Demostrado en Lean](cruces/CodexBAlineacion.lean#L57).
Para un destino de denominador reducido e, esto exige que e divida
\(2^i3^q-2^j3^p\). Es una condición sobre la **diferencia** de los
dos vectores. Cada peso por separado pierde esa información.

## Un control infinito que pasa también la prueba de bloques aislados

**Prueba escrita.** Fijados S y \(X_0\), partimos de cualquiera de
los controles de R114 y mantenemos sus bolas marcadas. Sea O su ciclo
racional de denominador d. Añadiremos una cantidad infinita de puntos.
Para **todo** x del mundo ampliado y cualesquiera L y B, todo peso p
suficientemente grande y después toda fecha n suficientemente grande
habrá \(L+1\) puntos de paso 1, por encima de B, que llegan en n pasos,
todos con peso p, al mismo \(T^n x\). Cada bloque tendrá su propio
origen fraccionario. Se puede imponer también cualquier caída fija
porque los orígenes crecen sin cota y el destino en O está acotado.

* Se añaden \(2^k z\) para \(z\in O,\ k\ge0\). Cierran hacia O por
  pasos pares y aportan \(O(\log X)\) puntos hasta X. Cada z es
  unidad en 3. Esto se cumple porque en una órbita periódica positiva
  hay un paso impar, su salida es unidad en 3 y esta propiedad persiste.
* Para cada L, [`intervalo`](cruces/CodexBCopiasRejilla.lean#L66)
  da un umbral de pesos. Elegido \(p\ge1\) por encima de él, fijamos
  una longitud \(j=j(L,p)\) válida. Para cada k suficientemente grande
  y cada \(z\in O\), tomamos **un** bloque de longitud \(L+1\), paso 1,
  que llega a \(2^k z\) en j pasos de peso p. Su numerador de destino
  es unidad en 3 y \(2^k z\ge3^p\). Se añaden los bloques y sus
  primeros j pasos. A partir de ahí estaban ya incluidos. El tiempo
  total hasta z es \(j+k\). Para cada x de la nueva clase y n grande
  se usa \(z=T^n x\) y \(k=n-j\). Para x entero sirven los bloques
  ya disponibles en los enteros.
* Para comprobar el tamaño, en un paso de T el sucesor de y es a lo
  sumo \(2\max(1,y)\). Si \(k\ge2j\), cada punto de los j pasos,
  incluido el origen, es al menos \(2^{k-j}z\ge2^{k/2}z\). En efecto
  el sucesor superior a 2 obliga a que el predecesor supere 1, y se
  aplica la cota hacia atrás. Se conserva el intervalo hasta \(X_0\).
* Se enumeran los pares \((L,p)\) admisibles. Se aumenta el umbral de
  k para el par número h hasta superar la suma de los costes
  \(|O|(L+1)(j+1)\) de los primeros h pares. Se toman umbrales
  estrictamente crecientes. Para cada k se añaden a lo sumo k puntos
  de esos bloques y sus trayectos. Hasta X intervienen sólo
  \(k\le2\log_2 X\). El total adicional es \(O(1+\log^2 X)\).

La ampliación es localmente finita y estable. La densidad de cada palabra
se conserva por la cota anterior. Todos los restos binarios altos ya
estaban presentes. Se conservan la integridad exigida, los signos y el
tramo bajo. Hay un solo ciclo añadido y los potenciales de la definición
4.8 de Doan siguen sin funcionar porque los enteros positivos siguen
presentes. Las bolas elegidas en R114 ya estaban completas en la rejilla
y no cambian. En suma, los cinco datos y los bloques aislados son
compatibles con otro ciclo en este mundo. La clase adicional tiene
densidad natural cero, así que la [positividad de cada clase en los
enteros](puente/CodexBClaseComun.lean#L25) todavía separa este control.

## Para qué sirve y hasta dónde llega

La alineación entre pesos consecutivos cruza la prueba de Doan en estos
mundos para todo S y toda cota. Es una formulación de la integridad por
las relaciones entre ramas. **Todo entero la cumple**, también un
eventual contraejemplo entero. Para resolver Collatz faltaría una
condición que, además de detectar los racionales añadidos, impida otro
destino dentro de los enteros. Es importante conservar este control
cuando se evalúe esa condición.
