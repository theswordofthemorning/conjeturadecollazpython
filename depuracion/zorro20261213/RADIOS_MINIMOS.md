# Ratón y Leonas · El visitante más cercano en los 1918 padres

15 de diciembre de 2026 · [Distancia y plazo](DOS_POR_CIFRA.md) · [Radio 128](DESPLAZADOS.md) · [Copa de los radios mínimos](COPA_RADIOS.md) · [Dos controles](evidencia_radio_minimo.txt)

**Esperar hasta el segundo miembro del padre cambia cuatro respuestas.** Cuando se deja libre el radio, en 27 y 871 aparece un visitante donde no podía haberlo para el representante inicial. En 1819 y 12135 se acorta la distancia. Los otros 1914 mínimos ya se consiguen de entrada. La distancia se mide en el corte 16, aunque el visitante puede llegar con otro reloj.

Usamos T en positivos con (3x+1)/2 para el impar y x/2 para el par. Seguimos pasando por 1 y contamos las entradas impares desde cero. Trabajamos con los 1918 padres que carecían de visita en 0<|d|≤128 al exigir un menor desde t=0. Para un padre r, poner M=589824, n=r+Mt, x=T¹⁶(r), w=w₁₆(r), p=w+2. El centro en 16 es X=x+3ᵖt.

## El mismo parámetro en el centro y el visitante

Para una distancia con signo d≠0 buscar m, j, B tales que desde algún t₀ y para todo t≥t₀ se tenga

    0 < m+Bt < r+Mt,    Tʲ(m+Bt) = X+d,
    v = wⱼ(m+Bt) ≤ p,    B = 2ʲ·3^(p−v) ≤ M.

m es el término independiente. Sólo se evalúan en T los visitantes positivos. Se minimiza lexicográficamente (|d|, d, j, m, B). Con la exigencia inicial se impone 0<m<r. Al admitir una cola se requiere B<M o bien B=M con m<r. Como 2²⁰>M basta j entre 0 y 19.

La búsqueda tiene un límite de partida. El visitante n−2¹⁶ es menor y positivo desde t=1 y comparte las primeras 16 paridades. Da d=−3ʷ. Para cada j escribir el visitante como b+2ʲz, 1≤b≤2ʲ. Con y=Tʲ(b) y v=wⱼ(b) se obtiene en la salida y+3ᵛz. El entero z que fija el intercepto se elige entre ⌊(x−y)/3ᵛ⌋ y el siguiente, recortados al intervalo permitido. Para estos padres la [inversión del centro](RAMA_IMPAR.md) sólo permite la propia identidad, excluida por el orden estricto.

Un control físico independiente recorre en t=0 y t=1 los candidatos desde 1 hasta 19M/9. Para justificar el límite, por [la cota de un sexto](DOS_POR_CIFRA.md#cuánto-obliga-la-distancia), en cualquier t suficientemente grande

    0 ≤ 2ʲ(X+d)/3ᵛ − (m+Bt) ≤ 2ʲ/6.

Al cancelar la pendiente, la desigualdad vale también en t=1. En estos padres 0<x<3ᵖ y |d|≤3ʷ=3ᵖ/9 para todo aspirante al mínimo en la cola. Luego (8/9)B−2ʲ/6 < m+B < (19/9)B. En particular es positivo. Cuando B<M el orden en la cola es automático. Cuando B=M se comprueba en t=1. Cada candidato físico de t=1 se prolonga por traslación, sin necesidad de extrapolar paridades a valores negativos. En t=0 basta comparar con r. El control confirma que en los 1918 mínimos se puede tomar t₀≤1.

## Resultados

| Peso w | Padres | Radio mínimo de la cola, extremos | Sin visita inicial | Con radio inicial mayor y finito |
|---:|---:|---:|---:|---:|
| 12 | 297 | 9 a 243 | 1 | 0 |
| 13 | 1161 | 135 a 3280 | 0 | 0 |
| 14 | 385 | 594 a 69201 | 1 | 1 |
| 15 | 70 | 14013 a 1091178 | 0 | 1 |
| 16 | 5 | 4782969 a 11691702 | 0 | 0 |

En r=27 se tiene x=233. El visitante 27+559872t llega a X+9 en ocho pasos. Cuando t=0 es el propio origen. En r=871 la distancia elegida es +7959. En r=1819 el radio baja de 37362 a 35295 y en r=12135 de 639387 a 369522. El mayor radio necesario aparece en r=65535 y el signo es negativo. Con 128 se alcanza uno de los 1918 padres, con 256 se alcanzan 488 y con 1024 se alcanzan 1130.

[Tabla de mínimos](radios_minimos_20261215.jsonl). Cada fila guarda r, x, w, máscara del corte binario 19 por X módulo 8, máscara de los ocho niveles, mínimo inicial o null, mínimo de la cola y t₀. Los dos mínimos usan el orden de las cinco coordenadas indicado arriba. El primer visitante por distancia puede no ser el más rápido en reunirse con el centro.

Desde este directorio, con NumPy y [los padres de Lean](RAMA_IMPAR.md#reproducción) en pendientes.txt, se reproducen ambos controles.

    python3 -B control_radio_minimo.py --salida .
    python3 -B verificar_radio_minimo.py --salida . --pendientes pendientes.txt

[Por palabras del visitante](control_radio_minimo.py) y [por el origen físico](verificar_radio_minimo.py) dan los mismos mínimos. La [prueba de encuentro](COPA_RADIOS.md) utiliza el mismo t para aplicar estas fórmulas y descontar la parte cubierta anteriormente.
