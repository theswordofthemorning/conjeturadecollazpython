# Vicuñas · Un solo camino infinito por clase que escapa

[Inicio](README.md) · [Cómo se calcula G](CodexBTecho.md) ·
[Vueltas largas](CodexBVueltas.md) · [Cuántos nombres podrían escapar en L](CodexBProporcion.md)

**Resultado central.** Es posible leer la clase de un origen de dos
maneras. T conserva la trayectoria usual. La regla L conserva la identidad
y usa únicamente comparaciones finitas por altura. En cada clase, las
órbitas de L se reparten así.

| Destino bajo el atajo T | Descomposición bajo L |
|---|---|
| T acaba en un ciclo | Todos los nombres dan vueltas finitas |
| T escapa sin repetir | Un camino infinito nacido en el mínimo de la clase. Todos los nombres fuera de él dan vueltas finitas |

Las vueltas de L pueden ser arbitrariamente largas incluso dentro de
la clase del 1. Una vuelta de L por sí sola no prueba la convergencia
de su miembro bajo T.

## La regla

Trabajamos con \(\mathcal O=\{6j+1,6j+3:j\ge0\}\) y las clases de
reunión con relojes libres. Para \(x\in\mathcal O\), avanzar con T
mientras las entradas sean impares. Llamar \(p(x)\) al primer valor par.
Es una cima local. Escribir \(x+1=2^d u\) con u impar. Entonces
\[
                  p(x)=3^d u-1,\qquad 3\nmid u .
\]
Esta regla empareja biyectivamente los nombres de \(\mathcal O\)
y las alturas \(6k+2\). Para invertirla se extrae de \(p+1\) toda
su potencia de tres y se la reemplaza por igual potencia de dos.
El nombre resultante es impar y su resto módulo tres difiere de 2.

En la [lista por techo](CodexBTecho.md), abrir la altura \(p(x)\)
retira un nombre. Ése es el siguiente paso
\[
                          L(x)=G(p(x)/2).
\]
L es inyectiva. Ambos nombres se encuentran por T. Para calcular
\(L(x)\) bastan el propio x y las trayectorias dentro de la altura
\(p(x)\). En Lean se extiende L por la identidad fuera de \(\mathcal O\).

**Demostrado en Lean.** [La biyección de cimas](lean/CodexBCima.lean)
y [la función L](lean/CodexBRecorrido.lean), `total`, `mismo` y `previo`.
La forma por valoraciones se obtiene por iteración de
\(T(z)+1=3(z+1)/2\) sobre impares. La prueba formal de la biyección
usa directamente los caminos de subida.

## Lo que ve el 27

Miembro \(t=0\) del padre 27, dentro de los 6800 de fase 4.
[Recuento exacto](evidencia/CodexBCadenas.csv) con la
[comprobación por dos algoritmos](control/CodexBCadenas.py).

| x | Primera cima de x | L(x) | Fecha en la órbita T del 27 si es récord |
|---:|---:|---:|---:|
| 27 | 62 | 31 | 2 |
| 31 | 242 | 91 | 8 |
| 91 | 206 | 103 | |
| 103 | 350 | 175 | 17 |
| 175 | 890 | 111 | 22 |
| 111 | 566 | 283 | |
| 283 | 638 | 319 | |
| 319 | 3644 | 159 | 39 |
| 159 | 1214 | 607 | |
| 607 | 4616 | 27 | 45 |

Las cimas récord salen en orden. Los pasos intermedios de L pueden
venir de otras ramas. Por ejemplo, después de 31 la órbita T llega
a 242 y a 121, mientras L incorpora a 91, que alcanza 206, 103 y
luego 155. En este cruce T desde 121 pasa por 182 y 91.
La presencia de nombres en L tampoco garantiza que T pase por todos
ellos. Desde 175 se va a 263, 395, 593, 890 y 445. El 111 viene por
otra entrada y pasa por la cima 566.

## Prueba por cadenas a techo finito

A techo b dibujar solo las flechas \(y\to L(y)\) con \(p(y)\le b\).
Los dos extremos están por debajo de la altura de la flecha. Al tener
a lo sumo una entrada y una salida, quedan cadenas y vueltas. Los
nombres sin entrada son exactamente los activos, pues añadir una
flecha retira a su destino de la lista.

**Conservación de la salida.** Si \(p(y)\le b\), y y \(L(y)\) tienen
la misma primera salida por encima de b, o ambos quedan confinados.
Se comprueba al incorporar la cima con los dos casos de la unión de
componentes. Al aumentar b se prolongan las dos trayectorias desde el
mismo sitio. Se puede aplicar la propiedad a cada flecha del camino.

Cada líder a de salida s encabeza una cadena que termina en z con
\(p(z)>b\). En efecto, al entrar un nombre nuevo su cadena consiste
en él mismo. Si la última cima de una cadena entra en el techo, se
conecta con el nombre que sale de la lista. Si era su propio líder
se cierra una vuelta. Si se retira el líder de otra cadena, se unen
ambas y queda activo el menor de los dos líderes. En este último caso
el camino hasta el nuevo nombre contiene un origen estrictamente menor.
Es la alternativa formal de [`dos_casos`](lean/CodexBCadenas.lean).

La cadena abierta empieza en el mínimo de sus nombres porque todos
tienen salida s. Al final del camino, la subida impar de z todavía no
ha terminado cuando se sale por s, de modo que \(p(s)=p(z)\).
Aquí se extiende p por \(p(s)=s\) en pares.

## Por qué hay un solo camino infinito

Si un nombre x no vuelve en L, hay dos posibilidades. Si no le llega
ninguna flecha, está activo para siempre. Si le llega la flecha de y,
mirar el techo justo anterior a \(p(y)\). Si x encabezara la cadena
que termina en y, x volvería por esa flecha. Por lo tanto otra cadena
debe haber absorbido a x desde un nombre menor que también carece
de vuelta. Se puede repetir el argumento **por descenso estricto de
los nombres**. El proceso termina en un nombre sin predecesor.

El único nombre sin predecesor posible en la clase es su mínimo m
si T escapa. Los iterados de m por L son distintos, pues una repetición
en una función inyectiva daría un predecesor a m. Se ha excluido
también la posibilidad de un camino infinito en los dos sentidos.

Para cualquier mínimo de clase m y cualquier \(x\in\mathcal O\)
de su misma clase queda la equivalencia
\[
 \bigl(\forall i\ge1,\ L^i x\ne x\bigr)
 \quad\Longleftrightarrow\quad
 \bigl(T^j m\text{ son todos distintos}\bigr)
 \ \land\ \bigl(\exists!\,i\ge0,\ L^i m=x\bigr).
\]
[Demostración formal](lean/CodexBRayo.lean), `arranque`, `en_clase`,
`al_minimo` y `criterio`.

## Cimas comunes y certificado del cierre

Fijar b. Si se encuentra por primera vez \(p(L^k x)>b\), sea s la
primera entrada de la órbita T de x por encima de b. Se tiene
\[
                           p(L^k x)=p(s).
\]
Las flechas anteriores estaban dentro del techo. La conservación
de la salida lleva la comparación hasta la última subida impar.
Para cualquier nombre sin vuelta hay una primera superación para
todo b, por inyectividad. Para una vuelta finita la igualdad se
aplica hasta agotar las cimas de esa vuelta.
[`marca` y `mismas_cimas`](lean/CodexBMarcasAltura.lean).

El siguiente certificado da la altura exacta del cierre de x.

1. A techo \(b\ge x\), la primera salida de x es exactamente \(b+1\).
2. Al incorporar \(b+1\), el líder de esa misma salida deja la lista.

Con esas dos condiciones, toda la vuelta de x queda en el conjunto
de orígenes cuya primera salida era \(b+1\). Una flecha con cima
\(\le b\) conserva la salida. Si la cima excede b, el primer punto
exterior es par y ha de ser esa cima. La nueva flecha apunta al líder
de la misma salida. El conjunto es finito y la función es inyectiva.

Recíprocamente, en una vuelta finita tomar su máxima cima \(b+1\),
alcanzada desde un único nombre y. Todas las demás flechas de la
vuelta están dentro de b y llevan hasta y. Por conservación de la
salida, \(L(y)\), que se retira, era líder de \(b+1\). Como todo
certificado encierra la vuelta, el **menor** \(b+1\) certificado es
exactamente la máxima cima de la vuelta.
[`altura_exacta` y `se_cierra`](lean/CodexBCierreCima.lean).

## Lo que faltaría para Collatz

Bastaría probar la existencia de un certificado para cada x admisible
y excluir las cimas de ciclos de T distintas de 2. Los dos controles
usan los mismos techos. Un ciclo ajeno al 1 dejaría una señal finita
en su altura máxima. Una fuga se manifestaría por el mismo m abierto
en cada techo y por los sucesores inequívocos en L.

El [control independiente](control/CodexBCadenas.py) coteja cada techo
hasta 240 y la partición a techo 125252. Allí hay 19011 vueltas
completas de L que agrupan 20083 nombres, y 20875 cadenas abiertas.
Una cadena abierta a esa altura puede cerrarse después.

