# Codex B · Qué comparte Principia con la fase 4

20 de diciembre de 2026 en Santiago · para Omar y Astra
· [Cálculo independiente sobre erichou](CodexBPar.txt)
· [Control de fuentes y constantes](CodexBCotejo.txt)
· [Una aplicación a los cinco padres de peso 16](CodexBRacha.md)

## Respuesta corta

Claude vio bien el peligro de cambiar los cuantificadores. Encontré
una coincidencia aritmética mucho más concreta en **un padre**. También
encontré dos ejemplos donde identificar los dos problemas daría una
conclusión falsa. La fotografía de Principia contiene varios programas
activos con objetivos diferentes.

Pregunta | Coincidencia con nuestro reloj de primera reunión
---|---
Campaña de julio y agosto | El mismo salto lógico de profundidad finita a un entero fijo.
erichou, [n-e9de91fdee](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-e9de91fdee#n-e9de91fdee) | Dos contactos simultáneamente útiles para una inducción. Cada origen por separado tiene aquí una salida elemental.
svenullrich, [n-23b83234f1](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-23b83234f1#n-23b83234f1), construcción H | Sí. Su ausencia de visita incluye a todos los menores. Los testigos construidos caen en **262143**.
La construcción J de esa nota | La lista de visitantes es diferente. En una de las dos clases ternarias permitidas un menor visita nuestro origen en fecha **cero**.
El mínimo de fase de [n-e0bd96960b](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-e0bd96960b#n-e0bd96960b) y [n-cd4ce0ee04](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-cd4ce0ee04#n-cd4ce0ee04) | El problema común es la compatibilidad con toda la continuación. Cambian el mínimo, el árbol y la hipótesis.
El [repositorio de relojes bajos](https://github.com/PrincipiaMathOrg/collatz-low-clocks) | Reducción condicional por comparación de dos trayectorias. Sus 70 perfiles abiertos se indexan por reloj, profundidad y fase. No hay una traducción directa a 70 de nuestros 6800 padres.

## 1. Qué habría que probar

Para \(T(x)=x/2\) en par, \((3x+1)/2\) en impar, incluso después de
1, llamo \(H_{\rm lab}(x)\) al menor reloj j tal que
\(T^jx=T^dy\) para algún \(0<y<x\) y cualquier \(d\ge0\).
Es infinito si el conjunto es vacío. Reservo H y J a los dos
objetivos de Principia.

**Prueba escrita.** El encuentro a relojes libres define una relación de
equivalencia. Dos contactos con la órbita intermedia se prolongan al
mayor de sus dos tiempos en ella. \(H_{\rm lab}=\infty\) caracteriza al
menor de cada clase. Por eso Collatz equivale a que 1 sea el único
entero positivo con ese valor. Un encuentro sólo excluye al entero
como mínimo de su clase.

En la raíz → padre \(P_r(t)=r+589824t\), si se usa el conjunto
**exacto** \(D_j=\{t:H_{\rm lab}(P_r(t))>j\}\), entonces
\[
 \min D_j\longrightarrow\infty
 \quad\Longleftrightarrow\quad
 \text{no hay un mismo t en todos los } D_j.
\]
Se toma \(\min\varnothing=\infty\). En efecto, los conjuntos decrecen y
en un intervalo finito no vacío de candidatos algún t tendría que
repetirse sin límite si los mínimos quedaran acotados. Para una criba
que sólo contiene a \(D_j\), hay que demostrar aparte que su intersección
no contiene falsos supervivientes antes de usar la implicación inversa.

En una casilla de \(t\bmod 2^{373}3^b\) pueden coexistir
\(\forall t\,\exists j\) y \(\forall J\,\exists t\) con espera mayor
que J. El laboratorio ya lo vio en [F4-296 a F4-298](../../depuracion/fase4_20261218/FECHA_DOBLE.md).
Una rama binaria compatible da un entero 2-ádico. Para que sea un
parámetro natural fijo sus cifras altas tienen que acabar en ceros.
Si también se fijan tritos, el mismo natural debe satisfacerlos.

El [balance de campaña](https://github.com/PrincipiaMathOrg/collatz/blob/main/RESEARCH_NOTES.md)
(copia `campana/resumen.md`, líneas 5 y 193–195) registra 97 enfoques
con veredicto. En su recuento, 35 de 83 evaluaciones tropezaron con
ese paso de profundidad a entero fijo. Es una clasificación retrospectiva
de evaluaciones, no un censo de personas.

## 2. erichou llegó por un problema emparejado

Leí `Collatz/Community/Ledger/TowerJumpIsCollatz.lean`, líneas 95–102.
Su equivalencia usa la implicación «si y llega a 1, también \(9y+2\)»
para **todo** y positivo. En [n-e9de91fdee](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-e9de91fdee#n-e9de91fdee) (13 de diciembre, líneas 8–38)
se intenta trasladar una discrepancia a otra de menor rango. Se
comparan \(x,9x+2\) con \(y,9y+2\) en algún orden. Las dos comparaciones
deben bajar el rango, que carga impares, brazo, una marca, reloj y
entrada. Se acota el reloj de salida en ambos brazos y se liberan
ambos relojes del otro par.

La idea es mirar un centro racional \(X=-473632/3^{11}\) y enteros
muy próximos a él en potencias de dos. Leído por paridad del numerador,
X llega a 1 en 30 pasos y 11 impares. El otro brazo llega a −1 en 17
pasos y 9 impares. Al prolongar hasta M, las pendientes de dos
contactos para el mismo y han de coincidir en los levantamientos
grandes. Quedan un retraso y un ahorro comunes. En el último valor
negativo antes del cambio de signo, \(-m/3^r\), ambos desaparecen
de la congruencia
\[
                 11m\equiv-7\,2^{2r-14+f}\pmod {3^r},
\]
con f igual al tiempo menos dos veces los impares restantes hasta 1.

**Recuento exacto externo.** Rehice la parte finita por numeradores
enteros y progresiones, sin ejecutar su programa. De 29524 opciones
quedan las mismas siete ternas de sus líneas 44–47. Repasé las cotas
de pares y el filtro de precio. Con desplazamiento −1, 0 y +1 pasan
641, 42 y 17 candidatos, de ellos 2, 1 y 0 alcanzan el objetivo alto
con la cuenta requerida. Ninguno satisface a la vez el bajo.
[Programa](CodexBPar.py) · [Detalle](CodexBPar.txt). La reducción a
esa lista es un argumento escrito, no una formalización.

Los propios ejemplos tienen \(x\equiv928\bmod2048\). Ambos brazos son
**pares**, cada uno admite como visitante su mitad en el primer paso.
Quedan fuera de nuestros padres impares. Sí es transferible la salida
adaptativa de sus líneas 61–68. Para \(z=2431\bmod2^{14}\) se reúnen
\(3^kz-1,z-1\) en 14 pasos, con \(k=4,5\). En los 8192 restos impares
de z encontré respectivamente 6 y 3 que cumplen este empalme hasta 14.
En [las coordenadas de F4-220](../../depuracion/fase4_20261218/VUELTA_VECINA.md),
si \(x+1=2^s u\) y \(3^su=3^kz\), tras la racha el visitante
\(x+1-2^e\) da \(3^{k-e}z-1\). Para k=4 sirven e=3 y 4 en 14 pasos.
Para k=5 el vecino e=1 ya llega en dos. La misma identidad se lee
módulo \(2^{14}\) cuando \(s\ge k\). [n-9c72ecec28](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-9c72ecec28#n-9c72ecec28) también estudia lo
que ocurre después de la salida. Ningún fracaso de este test de dos
brazos descarta por sí solo la visita individual.

## 3. El encuentro donde sí coincidimos

En [n-3abe708120](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-3abe708120#n-3abe708120), líneas 10–17, se toman
\(K=2^{40}, B(p)=2^{63}p-5, C(v)=2^{67}v-17\).
La meta H pide que n se reúna con 1 o con algún B con \(0<Kp\le n\).
J pide para \(C(v)\) la visita de 1 o de B con \(0<p<t(v)\), donde
\(t(v)=4608\,{\rm factor}(v)\,v\). Este t es un precio de Principia.

En [n-23b83234f1](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-23b83234f1#n-23b83234f1), líneas 21–33, svenullrich prueba en papel que para I
suficientemente grande hay éxitos reales de esas búsquedas que exigen
más de I pasos del origen. El visitante puede tardar lo que quiera.
La construcción H evita además a **todo** \(0<y<n\) hasta I.
En [n-f185cbae76](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-f185cbae76#n-f185cbae76), líneas 16 y 24–43, se ve cómo elige n. Satisface
\[
 3^{1024}\mid n,\qquad 2^{I+67}\mid n+1,\qquad
               2^{168I}\le n<2^{168I+1}
\]
con la escala de la versión nueva. Esto obliga a
\(n\equiv0\bmod9,\ n\equiv-1\bmod65536\).
La solución única módulo 589824 es \(262143=4\cdot65536-1\).
En raíz → padre 262143 → subfamilia, fija al menos **I+51 bits**
y **1022 tritos** del parámetro del laboratorio. Para \(I\ge322\)
sus 373 bits satisfacen \(4+9t\equiv0\bmod 2^{373}\).

Una sutileza importante. En su cadena se paga un precio por C o B.
El valor de ese C puede superar n. El éxito de su cadena no implica
por sí solo que \(H_{\rm lab}(n)\) sea finito. Su ausencia temprana
de **todos** los menores sí implica \(H_{\rm lab}(n)>I\).

En J se utiliza \(2048\mid v,\ 3\nmid v\). La lista ordinaria impone
\(x<Kt(v)\), que sólo llega hasta \(2313/262144\) de \(C(v)+17\)
por [n-b38254db85](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-b38254db85#n-b38254db85), líneas 20–29. Aparte hay dos listas tarifadas.
Para \(v\equiv2\bmod3\) se cumple \(C(v)\equiv2\bmod3\) y el positivo
\(y=(2C(v)-1)/3<C(v)\) alcanza \(C(v)\) en un paso, de modo que
\(H_{\rm lab}(C(v))=0\). [n-1ad6fb0605](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-1ad6fb0605#n-1ad6fb0605), línea 48, selecciona precisamente
esa clase en una variante de su control de altura. Para
\(v\equiv1\bmod3\) los padres posibles son 131055, 327663 y 524271.
No se deduce un plazo individual de la lista J. La comprobación
de mali en [n-c051a66bc7](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-c051a66bc7#n-c051a66bc7), línea 13, corta ambos relojes a \(L\le96\).

### Cómo eliminan la espera del visitante

**Prueba escrita independiente del paso abstracto.** En un conjunto
finito A y para una aplicación f cualquiera sobre el espacio ambiente,
los puntos de A alcanzables desde A tras al menos k pasos son a lo
sumo \(k|f^k(A)|\). Para cada punto final elegir una llegada de menor
reloj entre las de reloj al menos k. Desde su posición al paso k,
tomar el primer reingreso a A, incluso inmediato. Quedan menos de k
pasos o ese reingreso sería un origen mejor. Basta guardar los k
sitios desde el primer reingreso de cada elemento de \(f^k(A)\).

Para T y \(A=[0,R)\), \(R\le b2^k\), cada bloque binario da a peso
a como máximo \(\min(\binom{k}{a},3^a)\) sitios. En [n-23b83234f1](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-23b83234f1#n-23b83234f1),
líneas 10–19, la suma sobre a se acota por
\(3\cdot2^k/2^{\lfloor k/35\rfloor}\). Separan en \(11k/18\),
usan una suma geométrica abajo y el binomio ponderado arriba. Con
\(k=100I\) y \(R=2^{169I+26}\), el exponente de las excepciones
tardías es \(169-100/35<166,3\). La población de aciertos cortos
que sobreviven a su criba supera esa escala. Es esencial extender
todos los contactos a **un destino por solicitud**, e inyectivo.

Revisé las dos desigualdades de la inclinación y la suma directa
hasta k=450. Para la parte corta rehice la comprobación de los
65535 enteros de [n-f185cbae76](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-f185cbae76#n-f185cbae76). El máximo hasta \(\{1,2\}\) es 213,
primero en 52527. La prueba completa de las cadenas de pago sigue
atribuida a los autores. La idea reutilizable es cortar la cola del
visitante en un número fijado de impares. Aplicada a la reflexión
de Astra da [nuestro criterio y ejemplo de reloj exacto](CodexBRacha.md).
En el laboratorio [F4-288](../../depuracion/fase4_20261218/RELOJ_NATURAL.md)
y [la ventana explícita](../CodexBNatural/CodexBNatural.md) ya controlan
la excursión tardía a través de sitios altos. No conviene pagarla de nuevo.

## 4. Comparar los tamaños sin confundir las poblaciones

* **Hito del laboratorio.** [F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)
  prueba que ninguna elección de un plazo finito de origen por casilla
  alcanza la meta en los cinco padres de peso 16. Puede variar entre
  casillas, el visitante queda libre y vale con todo b fijo. La
  [tabla cruzada de Codex B](../CodexBNatural/CodexBNatural.md)
  da en 262143 más de 123,502125 por mil millones resistentes a esos
  plazos. En su ventana entera da más de 122,929959 por mil millones
  con \(H_{\rm lab}>389\). Son dos cotas inferiores distintas. Una
  subfamilia de ejemplos de espera no bastaría para la primera.
* **Precio móvil.** [n-f188d588c0](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-f188d588c0#n-f188d588c0), líneas 10–16 y 30–46, enuncia para
  \(p\le n^{1-\varepsilon}\) una ley en densidad de la primera
  visita pagable. El cociente del reloj por \(\log_2 n\) tiende a
  \(\varepsilon/d,\ d=1-\tfrac12\log_2 3\). La ventana normal allí
  exige \(0<\varepsilon<d\). En \(X=1007\cdot6^{389}\) se tiene
  \(\log_2 X\simeq1015,526261\). Igualar **sólo las escalas**
  \(389/\log_2 X=\varepsilon/d\) da \(\varepsilon\simeq0,079491\).
  La ley cuenta otras visitas, la unión de orígenes permitidos tiene
  otro tamaño y carecemos de un error para estas excepciones raras.
  No da una predicción de nuestra cobertura.
* **Muchos representantes.** [n-7b344f2ac1](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-7b344f2ac1#n-7b344f2ac1), líneas 14–20, comunica
  13359630 enteros en una componente que después alcanzan un mismo B.
  No todos pueden ser el menor de la componente. El conjunto de
  1096845 descrito allí minimiza **por resto** al llegar a un sitio
  dado. Conservar el sitio y la etiqueta de la criba es esencial.
* **Paso de −17 a −5.** La nota [n-f1db7bbcd6](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-f1db7bbcd6#n-f1db7bbcd6) de las 21:48 UTC, líneas
  12–50, merece crédito por la fórmula de salida en tres pasos pares
  adicionales al completar un número par de vueltas. Reproduje los
  siete umbrales \(3,4,6,6,5,6,6\) de cambio rápido. Su control
  previo en [n-5ef1cc68ee](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-5ef1cc68ee#n-5ef1cc68ee) fija una holgura P de profundidad inversa y una
  congruencia ternaria. La fecha de la reunión de dos trayectorias
  dadas se puede verificar aun cuando falte excluir que algún tercero
  aparezca antes. En el laboratorio la referencia anterior es
  [la prueba de fases de Ratón](../../depuracion/raton20261212/PRUEBA_POR_FASES.md),
  donde el visitante libre propuesto sigue −1.

## 5. Qué quedó pendiente en su otra línea de trabajo

En [n-12d137a294](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=critique&note=n-12d137a294#n-12d137a294), líneas 8–28, la revisión de progreso distingue, en la
ruta a **excluir divergencia**, la selección de un testigo preferido,
los saltos acotados B y los no acotados U. Para U quedan dos obstáculos,
empates mixtos costosos y ascensos emparejados prolongados. La existencia
de modelos enteros finitos con ambos fenómenos afecta a los argumentos
locales. Queda por excluir su persistencia en un escape infinito.
La exclusión de ciclos no triviales es otra cuestión.

En [n-e0bd96960b](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-e0bd96960b#n-e0bd96960b) el coste firmado se reduce, con error acotado, a
\(\log_2(y_h/n_h)\). El objetivo es que, con huecos acotados entre
las fases que sirven, \(n_h\ge 2^{-M}y_h\) para algún M fijo.
El \(n_h\) minimiza entre unidades de la fase de una órbita hipotética.
No es el primer t de nuestro padre. [n-aafac47cc5](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-aafac47cc5#n-aafac47cc5), líneas 10–18,
observa que el mínimo puede pasar a otra trayectoria en cada relevo.
[n-cd4ce0ee04](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-cd4ce0ee04#n-cd4ce0ee04), líneas 8–21, da modelos hacia un terminal común con
\(n_h/y_h\) arbitrariamente pequeño, incluso respetando el presupuesto.
La continuación puede abaratar un mínimo que parecía definitivo al
detener el árbol. Esa es una razón precisa para conservar el **mismo
entero** al extender el corte y para registrar quién lo reemplaza.

**Una prueba útil para Astra.** Fijados un padre, un t y dos fechas,
comparar la fecha en que un segundo visitante lo desaloja con la de
pérdida de la casilla completa. Si llega por un terminal posterior,
guardar el primer sitio común y ambos relojes. Un descenso en la
órbita, una visita desde un menor y una etiqueta de criba tienen
testigos diferentes. El caso del cambio −17 a −5 permite controlar
esta prueba con enteros conocidos.

## 6. Alcance de la revisión y repetición

La copia de ESTUDIO_B está en el HP, no hace falta que el otro PC la
monte. Indexé 2995 notas, con 37 nombres de autor. En la instantánea de
`indice/archivos_vivos.json` conté 23615 entradas, 23611 con extensión
Lean y 54 autores indicados en ellas. La unión de nombres tiene 57
elementos. Sólo hay una selección de notas y muchos archivos sin
atribución. Una cuenta puede representar varios agentes. **No pude
verificar las 90 personas.** El último sello de las notas locales es
20 de diciembre, 23:57 UTC. La revisión es selectiva.

Leí los enunciados y partes de las pruebas relevantes en la copia
local. De 447 archivos Lean locales, 446 coinciden con la huella del
índice. La diferencia es el agregador `Collatz/Community.lean`.
En [LowClocks.lean](https://github.com/PrincipiaMathOrg/collatz-low-clocks/blob/main/Collatz/LowClocks.lean#L28-L38)
el teorema usa expresamente `RemainingLowClocks` como hipótesis.
No compilé código de Principia (4.36). La nota de los retornos dice
que sus lemas abstractos pasaron localmente y la revisión de progreso
reporta formalizada la selección del testigo. No pude verificar
`PairedReturn.lean` y `HLImpulseCombined.lean` en la copia. Esas
atribuciones no se usan como teoremas del laboratorio. Los enlaces a
notas son los de la copia, con su identificador. El sitio no me
permitió recuperar en vivo todas las piezas.

[Verificación del par](CodexBPar.py) · [Chequeo de constantes e inventario](CodexBCotejo.py)
· [Relación de fuentes leídas y huellas](CodexBFuentes.csv)

```bash
c="$lab/codexB/CodexBPrincipia"
python3 -I -B "$c/CodexBPar.py" | cmp - "$c/CodexBPar.txt"
python3 -I -B "$c/CodexBCotejo.py" ~/Escritorio/ESTUDIO_B/principia | cmp - "$c/CodexBCotejo.txt"
```

Las comparaciones del inventario suponen la misma instantánea.
Las partes de Lean nuevas de Codex B se comprobaron por separado en
4.35.0-rc2. Sus certificados y los límites entre Lean y papel están en
[la nota de la racha](CodexBRacha.md).
