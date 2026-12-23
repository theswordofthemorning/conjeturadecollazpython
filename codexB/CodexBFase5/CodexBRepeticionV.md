# La lista de todas las V se repite en el mismo orden

Codex B · 21 de diciembre de 2026 · [Cruces](CodexBRelaciones.md) · [Índice](README.md)

Para cada V podemos elegir **dos V consecutivas** que pasan por ella.
Las que pasan por 4 van primero, luego las que pasan por 10, luego por
16, y así para siempre. Puede haber huecos entre cada par y el siguiente.
Todas las parejas llegan a su destino en los mismos 23 pasos del atajo T,
con cinco pasos impares cada una.

**Ejemplo.** La primera V del 27 es \(82=V_{13}\). Para ella la
tabla elige 2830612 y 2830618. Se juntan en 398056 en el paso 8
clásico. Ambas pasan por 82 en el paso 28 clásico, equivalente aquí
a 23 pasos del atajo. Son la fila 7371 de [las parejas de ocho pasos](CodexBOchoPasos.md).
[Demostrado en Lean, `ejemplo`](cruces/CodexBPrimeraSeguidas.lean).

## Dos preguntas distintas

| Qué se exige | Mínimo exacto | Dónde está probado |
|---|---:|---|
| Una pareja de V consecutivas se encuentra en el mismo paso de C | 8 | [`minimo`](cruces/CodexBPrimeraSeguidas.lean) |
| Para **cada** V hay un par consecutivo que pasa por ella, con duración D de T y peso w comunes | 23 de T | [`fecha`](cruces/CodexBRelojV.lean) |
| La misma condición, midiendo \(D+w\) | 28 de C | [`clasica`](cruces/CodexBRelojV.lean) |

T divide entre dos si el viajero es par y hace \((3x+1)/2\) si es
impar. En C el último caso cuenta dos pasos. El peso w cuenta las
entradas impares de los D pasos de T. Ambos mapas continúan después
de 1. En las dos últimas filas se exige llegar al destino designado.
El encuentro puede haber ocurrido antes.

A 23 pasos sólo sirve \(w=5\). Con ese peso sirven todos los \(D\ge23\),
incluso manteniendo el orden de la selección. El peso mínimo entre
todas las duraciones es 3. Los umbrales para los pesos más pequeños
son éstos, sin exigir orden.

| w | Primer D par | Primer D impar |
|---:|---:|---:|
| 0, 1, 2 | imposible | imposible |
| 3 | 44 | 49 |
| 4 | 32 | 27 |
| 5 | 24 | 23 |

**Por qué bastan controles finitos.** Para subir dos pasos, se elige
la pareja destinada a \(4V_n=V_{4n+2}\) y se añaden dos divisiones.
Así se propaga cada columna. Los casos positivos se obtienen con
[tablas](cruces/CodexBTablasV.lean). Para D=23 el primer índice es
\(h(n)=s_{n\bmod243}+2^{23}\lfloor n/243\rfloor\), donde s es
`lista23`. Los casos negativos usan un destino sin pareja posible,
comprobado mediante [recorrido inverso exhaustivo](cruces/CodexBExcluyeCopias.lean).
Para excluir todos los \(w\le2\), tras nueve pasos el primer viajero
habría gastado ya sus dos pasos impares y daría resto 19 o 23 módulo
27. Las restantes divisiones no permiten a la vez cubrir 4 y 10.

[Demostrado en Lean](cruces/CodexBRelojV.lean) ·
[Generador independiente de certificados](control/CodexBCopiasV.py).

## También funciona para N copias

Fijemos \(N\ge1\). Para cualquier peso w suficientemente grande,
cualquier inicio B y cualquier margen \(p\ge0\), todas las duraciones D
suficientemente grandes admiten una función h con lo siguiente.

* \(h(n)>\max(B,n)\) y \(h(n)+N\le h(n+1)\).
* \(h(n+3^w j)=h(n)+2^D j\). Una tabla finita determina toda la lista.
* Para \(0\le i<N\) el viajero \(x=V_{h(n)+i}\) llega a \(V_n\)
  en D pasos de T con w impares y \(2^p V_n<x\).

Se puede volver a aplicar la misma selección a cada origen. Para
\(I_0(z)=z\), definimos
\(I_{k+1}(z)=h(I_k(\lfloor z/N\rfloor))+(z\bmod N)\). Entonces
\(I_k\) es estrictamente creciente y

\[
 T^{Dk}(V_{I_k(z)})=V_{\lfloor z/N^k\rfloor},\qquad
 I_k(z+N^k3^{wk}j)=I_k(z)+2^{Dk}j.
\]

Son \(N^k\) orígenes seleccionados para cada V, con \(wk\) impares.
Se conserva el orden. Sólo los últimos grupos de N tienen garantizada
la vecindad. [Demostrado en Lean, `realiza`, `estricto`, `posicion`
y `tabla`](cruces/CodexBVRepetidas.lean).

## De las V a todos los padres a la vez

La [construcción general](cruces/CodexBCopiaOrdenada.lean) sirve
para todo módulo \(M>0\) y longitud \(L+1\). Con el mismo orden
de elección de w, B, p y D, hay una función a tal que, para cada
\(y>0\) no divisible por 3, **todos** los números

\[
 x=r+M(a(y)+i),\qquad 0\le r<M,\quad 0\le i\le L
\]

llegan a y con los mismos D y w. Además \(a(y)>B\) y
\(a(y+3^w M j)=a(y)+2^D j\). El orden se obtiene al apuntar
[las filas enteras](CodexBFilasEnteras.md) primero a \(2^{w+p}y\)
y añadir las divisiones finales. Así se cumple

\[
 2^p y<x,\qquad 0\le y-\frac{3^w x}{2^D}<2^{-p}.
\]

Dos destinos distintos quedan separados, pues el error es menor
que uno. [Cotas enteras](cruces/CodexBPosicion.lean) ·
[Identidad y separación](cruces/CodexBCopiaOrdenada.lean).

Para las V se toma \(M=6,r=4\). En el árbol de la fase 4 se toma
\(M=589824\) y se conservan los restos de los 6800 padres. La
posición elegida en cada padre es un viajero concreto. Al añadir
\(2^Dj\) a su parámetro se recorre una subfamilia a D bits y cero
tritos por debajo del padre. El destino se desplaza en \(3^w M j\).
No se atribuye a toda la subfamilia la clase del primer destino.

**Qué falta.** El argumento vuelve a producir cada clase que ya
exista. Si hubiese dos distintas, volvería a producir ambas. Sigue
abierto demostrar que las clases de esas listas coinciden entre sí.
