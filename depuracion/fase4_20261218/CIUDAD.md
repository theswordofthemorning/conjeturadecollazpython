# Una cita elegida en cada padre

[Cuatro visitas](CUATRO.md) · [Planilla](tandas.json) · [Controles](CONTROL.md)

Un bailarín puede encontrarse con otro que empezó más abajo cuando
él mismo sigue por encima de su altura inicial. Se puede elegir el
número de vueltas que dará imitando a −5, la duración de un último
tramo de impares y cuál de dos visitantes alcanzará. La elección
selecciona una progresión de orígenes en cada padre. Queda abierta
la cuestión de cómo cubrir los parámetros que no se eligieron.

Se considera \(T(x)=x/2\) en pares y \((3x+1)/2\) en impares.
El reloj empieza en cero, incluye el instante de encuentro y sigue
incluso después de pasar por 1. Todos los orígenes son enteros positivos.

## Cómo elegir los números

Sea \(n=r+589824t\) y \(w\) el peso de los primeros 16 pasos de \(r\).
El peso cuenta entradas impares. Elegir \(d\) según la tabla.

| \(w\) | \(d\) | Padres |
| ---: | ---: | ---: |
| 11 | 0 | 2625 |
| 12 | 2 | 2465 |
| 13 | 3 | 1250 |
| 14 | 5 | 385 |
| 15 | 6 | 70 |
| 16 | 8 | 5 |

En toda la casa \(T^{16}n=X_0+3^{w+2}t\), con \(X_0=T^{16}r\).
Las comparaciones de [Cabecera](lean/EntradaCiudad.lean) aseguran
que no se baja de \(n\) en los primeros 16 pasos. Además, si la altura
en 16 es \(2^d x\), se tiene \(2n\le x\) y \(x+5<4n\).

Fijar \(k\ge26\), \(s\ge0\) y \(f\in\{1,3\}\). Las ecuaciones son
\[
 X_0 + 3^{w+2}t = 2^d x,\qquad x+5=2\cdot 8^ku,\qquad
 9^ku=16v+13,\qquad v+1=2^s q,\qquad q\equiv f\pmod4 .
\]
Primero se fija \(u\) por
\(9^ku+3\equiv 2^{s+4}f\bmod 2^{s+6}\). Después se obtiene \(t\) por
la primera ecuación al sustituir \(x\). Las dos pendientes son impares.
Por tanto se selecciona una clase de \(t\) módulo \(2^{d+3k+s+7}\).
[`indices`](lean/EntradaCiudad.lean) construye una progresión entera
con este paso. No exige escoger el menor representante.

## Cuándo se encuentran

Tras \(16+d\) pasos el origen está en \(x\). Cada bloque de tres
pasos 110 multiplica \(x+5\) por \(9/8\). Después de \(k\) bloques
el sitio es \(32v+21\). Cinco pasos 10000 lo dejan en el centro
\(3v+2\). Sea \(j=16+d+3k+5\).

| Condición | Visitante \(m\) | Reloj \(i\) | Sitio |
| --- | ---: | ---: | ---: |
| \(3^s f\equiv1\bmod4\) | \(4^k u-1\) | \(2k+4\) | \(9v+8\) |
| \(3^s f\equiv3\bmod4\) | \(4\cdot8^{k-1}u-7\) | \(3k+3\) | \(v\) |

Ambos visitantes son positivos menores que \(n\) porque
\(8^k u<2n\). En los dos sitios elegidos se leen ahora \(s\) impares.
Al final de los impares las alturas más uno están en razón tres y
la menor es 3 módulo 4. Una mitad deja dos sitios distintos y la
siguiente operación los reúne. [Prueba de los dos lados](lean/EncuentroElegido.lean).

\[
 T^{j+s+1}n\ne T^{i+s+1}m,\qquad
 T^{j+s+2}n=T^{i+s+2}m .
\]
Es su primera igualdad con ese desfase de relojes, porque una anterior
con el mismo desfase se habría conservado. No se excluye que hayan
coincidido antes con otros índices ni que haya otros socios.

## Por qué no ha descendido

Para \(k\ge26\), \(3\cdot 9^k\ge64\cdot 8^k\). Basta comprobarlo
en 26 y multiplicar. Por tanto
\[
16(3v+2)=3\cdot9^k u-7\ge64\cdot 8^ku-7\ge64n.
\]
Las vueltas 110 nunca bajan del inicio de cada vuelta. La salida
10000 tiene el mínimo en su último sitio. Los \(s\) impares
posteriores suben y los dos pasos finales dejan al menos \(n\).
[Altura](lean/Altura.lean) comprueba estas comparaciones en todos los
instantes. Así, al paso \(j+s+2\), hay una cita con un menor y
[`Danza.socio`](lean/Ciudad.lean) descarta a \(n\) como mínimo de su
componente.

## Contraste de los extremos

En el [primer ensayo](evidencia/25.txt) se eligió un representante
por casa y por \(k=9,10,11,12\). El [segundo](evidencia/26.txt)
impone además \(s\) y \(f\) y sigue a ambos bailarines hasta la cita.
Con 25 vueltas, \(s=0\) y \(f=3\), en 2465 de los 6800 ejemplos ya se
había bajado de \(n\) al corte. No puede reducirse el umbral común a
25 manteniendo esta afirmación sobre la altura de la construcción.

## Qué comprobó el núcleo

[`porPadre`](lean/PadresCiudad.lean) toma directamente
[`QuinceMenos.pendientes`](../zorro20261213/QuinceMenos.lean).
Para cada uno de sus 6800 restos, para cada \(k\ge26\), \(s\ge0\)
y \(f\) igual a 1 o a 3, existe \(t_0\) tal que **todos** los
\(t=t_0+2^{d+3k+s+7}i\), \(i\ge0\), cumplen `Danza`. Esta propiedad
incluye el precio del visitante, la altura a cada instante, la
desigualdad anterior y la igualdad en los relojes dados.

Se proyecta la lista módulo 65536. La separación en ocho intervalos
y la eliminación de repeticiones conservan cada resto original.
Los grupos contienen 167, 178, 165, 169, 169, 173, 173 y 166
terminaciones verificadas con `decide +kernel`. `alzarCabecera`
extiende cada validación a todos sus traslados por 65536. El núcleo
no necesita confiar en la tabla de Python. [Axiomas](evidencia/axiomas.txt).

Dadas las 6800 casas, lo probado tiene el orden «para cada casa
y para cada elección de tiempos hay una progresión completa».
Retirar una casa requeriría «para cada miembro de esa casa hay un
socio menor». Sigue abierta esa segunda afirmación.
