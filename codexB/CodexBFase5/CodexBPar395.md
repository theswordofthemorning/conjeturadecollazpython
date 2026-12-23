# 257 y 258 llegan juntos, pero solo una entrada se conserva

[Inicio](README.md) · [Cuándo reaparece el árbol entero](CodexBOrdenV.md) · [Dos listas en un mismo padre](CodexBDoble.md)

## El recorrido

Usamos el atajo T. La fecha 0 es el origen. Cada impar anterior a la fecha
i cuenta una vez en \(w_i\). El precio a esa fecha es
\(\lambda_i=3^{w_i}/2^i\). La altura P es un récord físico si ningún
sitio anterior la alcanzó o superó. El árbol de P contiene todas las
primeras llegadas que cumplen esa condición, además de su raíz.

| Fecha | Desde 257 | Desde 258 | Qué cambia |
|---:|---:|---:|---|
| 0 | 257 | 258 | Ambos precios valen 1 |
| 1 | 386 | 129 | Uno ha pagado \(3/2\) y el otro \(1/2\) |
| 10 | 62 | 188 | Todavía van por separado |
| 11 | 31 | 94 | Llegan desde dos ramas de la V clásica de 94 |
| 12 | 47 | 47 | Se juntan con seis pasos impares cada uno |
| 25 | 350 | 350 | Hay récord de precio solo desde 258 |
| 28 | 395 | 395 | Récord físico para ambos. Precio común \(3^{18}/2^{28}\) |

La rama de 31 pasa por 94 en el mapa clásico antes de llegar a 47.
El atajo omite ese 94. El precio de la fecha 28 es inferior a \(3/2\).
Desde 257, su primer paso ya costó más. Desde 258, la fecha 28 sí
supera el precio de todas las anteriores. Los dos recorren el mismo
tramo final de 16 pasos.

## El experimento simbólico

**Demostrado en Lean** en [Par395](lean/CodexBPar395.lean). Para
cada entero \(t\ge0\) se toman
\[
 X=257+2^{28}t,\qquad Y=X+1,\qquad P=395+3^{18}t .
\]
En la fecha 12 vuelven a juntarse en \(47+3^6 2^{16}t\).
En la fecha 28 ambos están en P y ambos han dado 18 pasos impares.
Y entra en el árbol de P para todo t. En cambio,
\[
 T(X)-P=-9+(3\cdot 2^{27}-3^{18})t=-9+15\,232\,695\,t .
\]
Ya para \(t=1\), X rebasa P en su primer paso. Sigue llegando a P a la
fecha prevista. Esa llegada deja de ser su primera salida del intervalo
que termina en \(P-1\). Es el sentido exacto de «perder una rama».

La fórmula solo traslada esos dos viajeros. La condición para
[trasladar el árbol completo](CodexBPoda.md) usa además el peso máximo
de las demás entradas. Este par no está dentro de un mismo padre.
La [versión para una progresión prescrita](CodexBDoble.md) requiere
otra construcción.

## Dónde aparece en el laboratorio

**Recuento exacto.** El [control independiente](control/CodexBOrdenV.py)
reconstruye todos los árboles hasta \(P=65536\). [Las rutas](evidencia/CodexBPar395.csv)
muestran las fechas con ambos récords. La [tabla de alturas](evidencia/CodexBOrdenV.csv)
sitúa aquí el primer árbol con inversión. Contiene 71 entradas incluida
la raíz. Se pierden cinco al hacer copias suficientemente profundas.
El menor origen y el primero por precio siguen siendo 27. Mirar solo
esos dos nombres ocultaría lo ocurrido a 257.

