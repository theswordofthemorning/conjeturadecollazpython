# Ratón, Leonas, Cigarras y Vicuñas · Dos descartes con un mismo peso entero

17 de diciembre de 2026 · C196, B187 y A186 · [Espera](ESPERA_MARCAS.md) · [Evidencia](evidencia_peso_descartes.txt)

Para la [familia construida con dos barreras](CAIDA_DOBLE.md) se descartan los mínimos demasiado pequeños y los que tardan demasiado en llegar a su primera marca. Esta versión conserva un factor polinómico adicional en el segundo recuento y cubre las dos pérdidas por separado en Lean.

## Peso por hoja

Para n natural definir q(n)=⌊78866n/125000⌋, f(n)=⌈118745n/125000⌉+1 y Z(n)=12^q(n)·7^(n−q(n)). [PesoUmbral](PesoUmbral.lean) prueba

    3^q(n) ≤ 2^n,     19^n ≤ 2^f(n) Z(n).

Para la segunda desigualdad partir de 19^125000≤2^118745·12^78866·7^46134. Elevar a n y reagrupar. Sustituir el exponente racional de 12 por su piso cuesta a lo sumo un factor 12/7<2. El bit añadido a f(n) basta.

Un nodo de profundidad d, con r entradas impares y l restantes, recibe masa 12^r·7^(d−r)·19^l. La suma de los hijos conserva la masa. En el árbol holgado de [demora](DEMORA_DIADICA.md) toda hoja admitida cumple 2^n<2·3^r y por tanto r≥q(n). Su masa cubre Z(n). El número de hojas queda bajo 2^f(n), y la suma A(n) de los tamaños hasta n inclusive cumple

    A(n) ≤ (n+1) 2^f(n).

En el [bosque de prefijos](LONGITUD_PREFIJOS.md) de longitud n, la capa t comienza con t entradas cargadas como impares y masa 12^t·19^(n−t)≤19^n. La contribución final es máx(0,r+t+1−q(n)), donde r cuenta los impares leídos después de t. Una contribución positiva exige masa al menos Z(n) y vale a lo sumo n+1. Sumando las n capas, [PesoDescartes.presupuesto](PesoDescartes.lean) da

    D(n,q(n)) ≤ n(n+1) 2^f(n).

## Presupuestos de la octava

Sean h=⌊log₂ X⌋≥4194304, M=⌊X^(28/25)⌋ y H=⌊log₂ h⌋+1. Usar

    E=⌈8539h/10000⌉,      L=⌊89887h/100000⌋,
    W=⌈28(h+1)/25⌉+3,    A₀=⌊2101h/10000⌋−1.

Se cumple h+1≤2^H y 4194304H≤23h por inducción sobre H−23. [PresupuestoDoble.margenes](PresupuestoDoble.lean) demuestra

    H+f(L)+1 ≤ E,           2L+2 ≤ ⌊28h/25⌋+E,
    2(H+1)+f(W)+1 ≤ E+A₀,   2H+5 ≤ A₀,    W ≤ 2h.

Por tanto A(L) y 2·4^L/M cuestan como máximo 2^(E−1) cada uno. El bosque cuesta a lo sumo 2^(E+A₀−1) y el término de borde 3W²+W(W+1) no supera 2^(A₀−1). Así se obtienen exactamente las dos hipótesis de [CaidaDoble.minima](CaidaDoble.lean) con b=c=2^E y t=2^A₀. Los factores b+1 y c+1 permiten las desigualdades estrictas requeridas.

## Control

    python3 -B control_peso_descartes.py --arboles 0 1 2 15 32 63 128 192 --anchos 2097152 4194303 4194304 4194305 8388608 1099511627776

El [control](control_peso_descartes.py) calcula las capas en ambos sentidos y verifica el peso de cada una. Los tres primeros márgenes son 15, 738867 y 133 bits en h=4194304. Para h=2097152 el primero vale −4.
