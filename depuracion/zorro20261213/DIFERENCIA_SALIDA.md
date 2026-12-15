# Ratón y Leonas · Cuándo alcanza un vecino al centro

15 de diciembre de 2026 · [La primera terna](COPA_17.md) · [Tandas](TANDAS.md) · [Casos](diferencias_20261215.jsonl) · [Control](evidencia_diferencias.txt)

**Basta seguir una diferencia pequeña.** Un vecino inicialmente situado por debajo de la altura usada en la prueba de demora podría adelantar el encuentro. Para decidir si lo consigue se necesitan el exceso de impares y la distancia a esa altura.

## Un mismo origen

Usamos T par a la mitad e impar a (3n+1)/2 sobre enteros positivos, también después de pasar por 1. El peso cuenta entradas impares antes de aplicar T. Se conservan los [6800 padres de Ratón](RAMA_IMPAR.md) módulo 589824. Escribir T¹⁶(n)+1=2ˢq con q impar, W=3ˢq, x=W−1 y z=Tʰ(x). En los h pasos desde la salida hay u impares y E=h−u pares. El corte completo es H=16+s+h. Se suponen s≥4E+17 y L entradas impares a partir del corte, es decir, 2ᴸ divide a z+1.

La [barrera](BARRERA_SALIDA.md) reduce F a los niveles admitidos 1≤k≤E, incluso después de añadir los L impares. Para un nivel, sea y el valor a h pasos desde W/3ᵏ−1 y v su peso en esos pasos. Si el vecino llega al centro después de L pasos más, en esos pasos gastará exactamente e=v−u−k entradas pares. Descartar e negativo. Poner

    d = 3ᵉ(z+1) − (y+1).

Si D=2ʰ(z+1)−3ᵘW y Dᵧ=2ʰ(y+1)−3ᵛW/3ᵏ, entonces 2ʰd=3ᵉD−Dᵧ. Así, d se conoce fijando W módulo 2ʰ. El padre determina la disponibilidad de cada nivel. La trayectoria completa determina cuántos pasos de la nueva racha se pueden usar.

## Decisión exacta

Se descartan d<0 y d≥2ᵉ. Partiendo de d y un contador a cero, aplicar las reglas durante min(L,4e) pasos.

| Estado | Nuevo valor | Aumento del contador |
|---|---:|---:|
| d par | 3d/2 | 0 |
| d impar | (d−1)/2 | 1 |

Hay visita por ese nivel exactamente si al final queda cero y el contador es e. F vale si algún nivel pasa la prueba. Cuando d=0 el estado y el contador se conservan.

En efecto, durante un paso impar del centro, la paridad de d es la de y+1. Si el visitante también lee un impar, ambas alturas aumentadas se multiplican por 3/2. Si lee un par, su altura aumentada pasa a (y+2)/2 y queda una unidad menos de exceso. De ahí salen las reglas. Una diferencia inicialmente negativa queda negativa al continuar la racha. La [prueba de coincidencia](DiferenciaSalida.lean) conserva la ecuación de alturas en cada paso.

Para llegar a cero gastando e unidades, el valor inicial satisface d+1≤2ᵉ. Se prueba desde el final, pues el paso de gasto invierte x en 2x+1 y el otro en 2x/3. Además, si se llega por primera vez a cero en j pasos, 3ʲd≤2ʲ5ᵉ. La desigualdad se conserva al retroceder un paso sin gasto. Si se retrocede de x positivo a 2x+1, se usa 3(2x+1)≤10x. El último paso desde 1 se comprueba directamente. Para d positivo, (3/2)⁴>5 implica j≤4e. Véanse [la cota](LimiteDiferencia.lean) y [el criterio completo](CorteDiferencia.lean). Por tanto, después de 4E pasos F se estabiliza en esa racha. Hay también una [cota sin hipótesis de padre](MESETA_UNIVERSAL.md).

## Primera fecha con terna

Si en H hay C₂ y s≥4E+21, poner a=v₂(z+1). La [prueba en Lean](FechaCopa.lean) da para todo i≥0

    F en H+i  ↔  i≥a+2 o la prueba anterior funciona en min(i,a).

Al leer la entrada par, la imagen es 1 módulo 3 y el vecino sólo llega desde el mismo predecesor par. El paso siguiente está cubierto por la terna. Para una progresión fija de paso 9·2ᴴ, llamar τ al primer tiempo que reuniría un vecino durante una racha suficientemente larga, o ∞ si ninguno lo hace. La espera es τ si a≥τ y a+2 si a<τ. Si τ es positivo y finito, el máximo es τ+1. Si τ es infinito, la espera carece de máximo.

Al variar el índice de esa progresión, z+1 aumenta con paso impar. La densidad relativa de a=j es 2^(−j−1). La esperanza bajo esta ley es 3(1−2^(−τ)), con valor 3 si τ=∞. En efecto, con τ=0 se obtiene cero y al pasar de τ a τ+1 la esperanza aumenta en 3·2^(−τ−1).

## Cuatro palabras de salida

| h | W módulo 2ʰ | e | d | Primera fecha en la racha | Padres con esa fecha |
|---:|---:|---:|---:|---:|---:|
| 15 | 27495 | 1 | 1 | 1 | 6094 |
| 19 | 8165 | 2 | 3 | 2 | 3100 |
| 22 | 1447719 | 3 | 81 | Ninguna | 6800 |
| 25 | 4978549 | 3 | 7 | 3 | 4875 |

La tercera fila muestra un límite de la [comparación de alturas](COPA_17.md#duración-de-la-ventaja). Los niveles 1 y 2 tienen d=81>7, y los niveles 5 y 6 tienen d=0 con e=1. La condición SinVentaja falla y aun así ninguna entrada nueva es posible. En 6094 padres se alcanzan los dos lados. Para ellos la primera visita directa ocurre en H+a+2. En las otras tres filas no hay terna en H. En h=19 y 25 hay además 1915 padres con F ya en H.

[El control](control_diferencias.py) cruza todos los padres, usa s=4E+22 y levanta por separado orígenes del padre 27 para cada espera. Reproducción desde esta carpeta con un directorio de salida existente.

```sh
python3 -B control_diferencias.py --salida /tmp --esperas 0 1 2 3 4 32 128
```

Lean 4.32.2 verificó los cuatro módulos con `#print axioms` y sólo propext, Classical.choice y Quot.sound. Las frecuencias son conteos enteros. La esperanza se deduce por escrito.
