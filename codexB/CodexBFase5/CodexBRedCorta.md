# R50 · Cómo reconocer al mínimo de una red de V

Codex B · [Inicio](README.md) · [Lectura en ambos sentidos](CodexBDosLecturas.md) · [Período exacto](CodexBPeriodoDeRed.md)

**Demostrado en Lean.** Dentro de la equivalencia que generan los
enlaces de 14 y 28 de [R49](CodexBDosLecturas.md), si un viajero
tiene un compañero menor, siempre hay uno que se detecta con estos
tres límites simultáneos.

| Reloj de T | Plazo suficiente |
|---|---:|
| Desde el candidato | 98 |
| Desde el compañero menor | 126 |
| El más corto de los dos | 28 |

Los tres límites son óptimos. Se aplican aunque el componente siga
indefinidamente hacia adelante. Para detectar un descarte no hace
falta recorrer el componente entero. El compañero encontrado puede
a su vez simplificarse.

**Qué se descarta.** Un compañero menor por estas reglas excluye
al candidato como mínimo de su clase de Collatz y como menor
contraejemplo. El mínimo de este componente podría tener otros
compañeros menores por caminos de Collatz que la red omite.
Por ejemplo, el 91 es mínimo en la red y se encuentra con el 1 en
Collatz.

## Qué estamos decidiendo

Los vértices son los viajeros \(P_r(t)=r+589824t\) de los 6800 padres.
Se admiten exactamente las piezas de [R49](CodexBDosLecturas.md).
El encuentro de dos viajeros significa que, siguiendo esas piezas,
pueden llegar al mismo viajero z. Se admite la ruta vacía, de modo
que un viajero está también en su propia componente. Si z es el
extremo de un brazo no vacío, el atajo T desde el origen de ese
brazo termina en \(V(z)=3z+1\). Se cuentan aquí **pasos de T**, no
las fechas del mapa clásico C.

Se abre cada 28 que pueda descomponerse en dos piezas de 14.
Desde cada vértice hay a lo sumo una flecha abierta de salida.
Si un viajero alcanza dos vértices, uno de los dos alcanza al otro.
Esto prueba que el encuentro es transitivo y da la menor equivalencia
que contiene las dos piezas. Es una relación de equivalencia incluso
si se permite ir y volver tantas veces como se quiera.

[Comparación de recorridos](cruces/CodexBRutaAbierta.lean) ·
[Equivalencia generada y descarte](cruces/CodexBRedDeOmar.lean).

## Por qué basta un plazo fijo

Medir las dos duraciones en unidades de 14. Escribir
\(\lambda=3^9/2^{14}=19683/16384\). Por cada unidad de tiempo,
la cantidad viajero más uno se multiplica al menos por \(\lambda\).
Basta observar que una pieza de una unidad tiene al menos nueve
tritos y una de dos unidades tiene al menos dieciocho.

Al comparar dos caminos, retirar su cola común empezando por el
final. Si uno de los caminos queda vacío, el último paso del
otro ya da un compañero menor. En otro caso el encuentro tiene
dos entradas distintas, una de dos unidades desde a y otra de una
desde b. Por [R49](CodexBDosLecturas.md) hay sólo dos situaciones.

1. **El recorrido que llega por b empieza ahí.** Los dos últimos
   tramos son de dos y una unidades. Las ecuaciones de la
   bifurcación dan \(a+1<\lambda^5(b+1)\).
2. **El recorrido por b tiene un paso anterior desde w.**
   Este paso cuesta dos unidades. La otra rama empieza en a.
   Los últimos tramos son de tres y dos unidades. Las tres
   ecuaciones de R49 dan \(w+1<\lambda^5(a+1)\).
   En la cabecera 28415 se necesita un impar más en el paso 16
   de w. La igualdad \(4T^{16}w=27V(a)+50\) fuerza el resto 77
   módulo 81 y eso [garantiza el impar adicional](cruces/CodexBPesoDeBifurcacion.lean).

El margen sale de \(\lambda^6>3\). Las constantes aditivas están
incluidas en la [prueba de ambas cotas](cruces/CodexBCincoUnidades.lean).
Así, si antes del tramo largo ya se han recorrido cinco unidades,
su origen es estrictamente menor que el del lado opuesto. Para
obtener un compañero basta retroceder desde el principio de ese
tramo hasta cubrir cinco unidades. Al retroceder en piezas de una
o dos unidades, se consumen cinco o seis.

* Si el candidato está del lado largo y tiene un menor del lado
  corto, el prefijo puede tener a lo sumo cuatro unidades. En total
  hacen **cuatro más tres**, como máximo siete.
* Si el candidato está del lado corto, el compañero se toma a lo
  sumo a **seis más tres** unidades del extremo, como máximo nueve.

Los dos tramos finales difieren en una sola unidad. Para duraciones
i del candidato y j del menor se puede exigir además \(i\le j+5\)
y \(j\le i+7\).

[Sufijo de cinco o seis](cruces/CodexBSufijoDeCinco.lean) ·
[Análisis de los dos brazos](cruces/CodexBRelojesDeRama.lean) ·
[Criterio necesario y suficiente](cruces/CodexBNoventaYOcho.lean).

## Los dos ejemplos que obligan a alcanzar el plazo

Aquí \(x\) es el candidato e \(y<x\) su único compañero menor en
la red. La columna de cada subfamilia indica bits y tritos por
debajo del padre. Se muestra la fila cero de cada reducción.

| Dato | Reloj del candidato | Reloj del menor |
|---|---:|---:|
| Padre de x | 159 | 93951 |
| Índice de x | 36448774075480265255605284602 | 41726023140479683505691089516137955257 |
| Subfamilia de x | (98, 0) | (28, 62) |
| Padre de y | 93951 | 159 |
| Índice de y | 30403139832540709604999970745 | 34660017449709492475773613669456064250 |
| Subfamilia de y | (28, 44) | (126, 0) |
| Padre de z | 27 | 27 |
| Duraciones obligadas | 98 y 28 | 28 y 126 |

La primera componente contiene seis viajeros y la segunda siete.
La [salida exacta](evidencia/CodexBRedCorta.txt) enumera los pares
de tiempo y etiqueta en cada una. El programa también comprueba
la reunión por el paso clásico. El argumento de optimalidad de
Lean descarta toda alternativa en la red, sin restringir el tiempo
antes de empezar. Los plazos obligados se refieren a los dos
ejemplos individuales. El descarte se extiende a sus subfamilias
enteras por [R51](CodexBPeriodoDeRed.md).

[Certificar los extremos](cruces/CodexBExtremosDeRama.lean) ·
[Agotar la componente](cruces/CodexBDosTiemposObligados.lean) ·
[Ejemplo de 98](cruces/CodexBPunta98.lean) ·
[Ejemplo de 126](cruces/CodexBPunta126.lean).

## Uso

```sh
python3 -I -B control/CodexBRedCorta.py --padre 159 36448774075480265255605284602
python3 -I -B control/CodexBRedCorta.py --padre 93951 41726023140479683505691089516137955257
python3 -I -B control/CodexBRedCorta.py --entero 111
```

El [programa](control/CodexBRedCorta.py) prueba los cruces permitidos,
elige una reducción de módulo pequeño y la itera hasta el mínimo.
Cada reducción estricta disminuye un natural y conserva la
componente. La opción `--un-paso` se detiene tras la primera.
El código Python se contrasta con ejemplos. Las pruebas de Lean
cubren los teoremas, sin verificar el intérprete de Python.
