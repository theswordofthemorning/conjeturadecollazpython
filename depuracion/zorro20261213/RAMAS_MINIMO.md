# Ratón, Leonas, Cigarras y Vicuñas · Separaciones sucesivas en las ramas de un mínimo

16 de diciembre de 2026 · C142, B133 y A132 · [RamasMinimo](RamasMinimo.lean) · [PrimeraRama](PrimeraRama.lean) · [Evidencia](evidencia_barrera.txt)

Sea a>0 con la [condición heredada](PISO_MINIMO.md) de un código v positivo. En el mapa T de la [ventana exacta](VENTANA_EXACTA.md), S(a) denota todas las hojas en fecha cero, sin permitir pasos libres de T. Si hay varias hojas, existe una ruta que llega a c conservándolas todas, y una bajada desde c a b tal que

    c≡2 y b≡1 (mod 3),
    S(c) ⊆ {s} ∪ S(b) para una hoja s,
    4b≤3c+1 y c≥4v+1.

## Cómo se encuentra la separación

Seguir la prioridad P,D,V. La [fecha límite](PLAZO_HOJAS.md) se reduce en uno, dos y uno respectivamente. Una vertical traslada todas las previas y conserva las hojas. Al acabar sin vertical en clase tres módulo cuatro, todas las inversas conservan el mismo F y sólo queda un terminal. La hoja 1 ya está excluida.

En P la única previa que se puede perder está en cero. En D está en uno, pues la entrada inicial es impar. Una previa identifica una fuente única. Si se pierde alguna hoja, el padre y el hijo admiten sólo las siguientes posibilidades.

| Padre c | Hijo b | Motivo |
|---|---|---|
| 36n+26 o 108n+80 | c/2 | Previa en cero |
| 24n+17 | 18n+13 | Tc=36n+26 |
| 72n+53 | 54n+40 | Tc=108n+80 |

En las tres filas b≥3v+1, de donde c≥4v+1. En la tercera se puede bajar de b a 27n+20 y de ahí por R a 18n+13. Su clase uno fuerza c≥12v+5 y además c≡8 módulo nueve.

## Cuánto disminuye el valor antes de separar

Se tiene c=a o 4c≤3a+1. Si a≢2 módulo tres, 2c≤a. En efecto, mientras no haya una mitad P o V, D lleva a uno módulo tres y R queda excluida. Si a es impar de clase uno, D conduce a clase uno y V a clase cero. En ambos casos el hijo todavía necesita una mitad, así que 8c≤3a+1. La inducción está en PrimeraRama.lean. Aplicando estas desigualdades al hijo b se obtienen [las cotas en el origen](HOJAS_MINIMO.md).
