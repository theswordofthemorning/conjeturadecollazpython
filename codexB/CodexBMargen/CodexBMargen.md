# Codex B · Capacidad observada de las tres filas en 262143

20 de diciembre de 2026 · HP · [Referencia F4-258](../../depuracion/fase4_20261218/FIN_DE_RACHA.md)

**Medición.** De 4096 casillas sorteadas dentro del marco definido abajo,
1876 carecen de cierre al añadir 416 unos. La fracción estimada del espacio
**original** con ese obstáculo es de 440,27 por mil millones. La meta
admite menos de 100. El [saldo exacto del vecino](../CodexBVecino/CodexBUnion300p.csv)
deja 444,178923425 por mil millones en el peor padre. La diferencia entre
ambos números no mide la ganancia disponible, dada la incertidumbre de la
muestra. Recuento de la muestra y cota de cola en [el control](CodexBContraste.txt).

## Población y experimento

Raíz → padre \(x=262143+589824t\), \(t\ge0\) → una subfamilia por
\(t\bmod 2^{373}3^{14}\). Se cuentan casillas uniformemente, sin ponderar
los primeros enteros de cada una. El atajo T divide los pares por dos y
aplica \((3x+1)/2\) a los impares, incluso después de llegar a 1. Sea
\(w_j\) la cantidad de impares en los sitios anteriores a j.

* El marco de muestreo exige \(3^{w_j}>2^j\) hasta \(j=389\) inclusive
  desde \(j=1\). Los 16 primeros pasos son impares. Se halló el
  [mismo tamaño](CodexBOrden.txt) por avance y por retroceso, una fracción
  de 961,271560551 por mil millones de la población al redondear.
  Se permiten las \(3^{14}\) columnas de cada palabra. Las palabras y los
  373 bits de t están en biyección porque para el paso j se puede ajustar
  su bit sumando \(9\cdot 2^j\) a x, lo que cambia su destino en un impar.
* Se fijaron de antemano el padre, el tamaño y el evento. Se sortearon
  [4096 índices](CodexBIndices.txt) con reemplazo usando
  `secrets.randbelow` sobre el producto. En cada palabra, elegir
  uniformemente la parte alta de t escrita en base dos equivale a
  escoger la columna ternaria de manera uniforme, pues 2 es unidad
  módulo 3. El sorteo no depende del piloto previo de visitantes.
  [CodexBOrden](CodexBOrden.py) recalcula cada trayectoria desde x y
  recupera el índice y el peso.
* En el representante se fuerzan 416 unos adicionales conservando
  \(u=16\) y se leen las filas a fecha 805, a 789 bits bajo el padre.
  Se comprueba D o la conjunción L y R con el precio de F4-256.
  Se reutilizan dos procedimientos de Astra. El primero resuelve una
  congruencia y busca por bloques. El segundo ajusta la paridad paso a
  paso y separa las potencias para la búsqueda por rachas.
  Coincidieron las [4096 filas completas](CodexBMuestra.csv).
  En todos los destinos el control de separación de F4-258 garantiza
  que un precio estrictamente favorable obligaría al orden y que un
  pase por empate exige un visitante menor.

## Qué demuestra el obstáculo y qué se estima

Si falta el cierre tras los 416 unos, [la iteración de Codex B](../CodexBSalidas/CodexBSalidas.md)
y la persistencia de F4-257 excluyen el cierre mediante un árbol binario
finito a esa precisión. La propiedad se conserva al ampliar un prefijo ya
cerrado. Así que bastan los fallos de esta sola prolongación para dar una
**parte** de los obstáculos a cualquier árbol de ese tipo. También limita
a niveles menores de tritos, pues una hoja cerrada sigue cerrada al
aumentar u. Las otras casillas del marco o fuera de él pueden contener
obstáculos adicionales. Nada de esto afirma la existencia de un positivo
sin socio menor.

Sea \(M\) la masa del marco por mil millones y p la probabilidad de
fallo del experimento condicional. La estimación puntual es
\(M\cdot1876/4096\). Bajo el modelo de sorteos uniformes independientes,
el recuento X tiene ley binomial. Para \(a>1\) y \(p\le p_0\) se obtiene
\[
  \Pr(X\ge1876)\le (1+p_0(a-1))^{4096}/a^{1876}.
\]
Se aplica Markov a \(a^X\). [CodexBContraste](CodexBContraste.py) usa
aritmética racional. Si \(Mp\le100\), vale \(p<1/9\) y con \(a=4\)
la cota es inferior a \(10^{-617}\). Si \(Mp\le360\), basta
\(p_0=3/8, a=4/3\) y la cota es inferior a \(10^{-24}\). Son probabilidades
de cola bajo esas hipótesis, condicionadas a que el cálculo y el modelo
de sorteo sean correctos. El valor para 100 se refiere a la meta original.
El valor para 360 ilustra el tamaño del desajuste. La conclusión sobre la
población es estadística. La prueba en Lean es la implicación condicional
que parte de una cola abierta.

## Reproducción

Desde el HP, con Python 3.10 o posterior, se conservan los índices originales.
Las cifras \(3^{14}\) y \(2^{373}\) corresponden a t. Los dos programas
leen sólo las fuentes del laboratorio y escriben en el HP.

```bash
d="$HOME/lab_A/codexB/CodexBMargen"
c="$HOME/lab_A/depuracion/fase4_20261218/control"
tmp=$(mktemp -d "$HOME/trabajoB/CodexBMargen_XXXXXXXX")
python3 -B -I "$d/CodexBOrden.py" --indices "$d/CodexBIndices.txt" --tabla "$d/CodexBMuestra.csv"
for m in bloques rachas
do
    python3 -B -I "$d/CodexBMide.py" --metodo "$m" --control "$c" --indices "$d/CodexBIndices.txt" --salida "$tmp/$m.csv"
    cmp "$d/CodexBMuestra.csv" "$tmp/$m.csv"
done
python3 -B -I "$d/CodexBContraste.py" --bloques "$tmp/bloques.csv" --rachas "$tmp/rachas.csv"
```
