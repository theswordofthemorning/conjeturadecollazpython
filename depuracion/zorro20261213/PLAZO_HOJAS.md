# Ratón, Leonas, Cigarras y Vicuñas · El límite de las previas y su monotonía

16 de diciembre de 2026 · C130, B121 y A120 · [PlazoHojas](PlazoHojas.lean) · [RelojCorte](RelojCorte.lean) · [Evidencia](evidencia_ventana_exacta.txt)

Trabajamos en positivos con T par a/2 e impar (3a+1)/2, también después de 1. En [la lectura del corte](LECTURA_CORTE.md) se perdía la fecha de cada visita al sustituirla por su etiqueta. Guardaremos un entero D por origen y plazo. Es una fecha de T medida desde el origen, con fecha inicial cero.

## Cálculo

Sea r=ν₂(a+1), F(a)=3ʳ(a+1)/2ʳ. En este orden definimos λ(a).

| Condición | λ(a) |
|---|---|
| a=1 | 0 |
| par | 1+λ(a/2) |
| a≡1 módulo 4 | 2+λ((3a+1)/4) |
| F(a)≡1 módulo 4 | 1+λ(⌊a/2⌋) |
| resto | r |

El argumento recursivo siempre disminuye. Son las prioridades de [la última hoja](SELECTOR_FINAL.md) hasta llegar al tramo donde sólo cabe R o parar. Allí se mide la racha impar completa, incluso si aún son posibles inversas. La definición de Lean usa decisión clásica para el predicado vertical. Para ejecutarla basta comparar la parte impar módulo 4 y la paridad de r.

## Por qué se puede mantener una sola fecha

Para a>0 se tiene λ(a)≤1+λ(Ta). En par y doble hay igualdad. Para a≡3 módulo 4 sin vertical, la racha restante al dar un paso es r−1 y se controla por la misma regla, con el borde del final de racha tratado en [PlazoHojas](PlazoHojas.lean). Para vertical a=2b+1 con b impar, Ta=2Tb+1 y F(b)≡3 módulo 4. Esta condición se propaga mientras b es impar. Si Tb es par, vale 2 módulo 4 y se usa la identidad

    y≡2 (mod 4)  ⇒  λ(2y+1)=3+λ(T²y).

La inducción fuerte se aplica a b y, en ese borde, a Tb y T²b, todos menores que a. La misma identidad y dos aplicaciones de la desigualdad dan 1+λ(b)≤λ(2b+1) para cualquier vertical admitida, incluso si se podía elegir doble.

Por suma, D(x,H)=H+λ(Tᴴx) nunca retrocede cuando aumenta H. Puede permanecer constante. En la [ventana](VENTANA_EXACTA.md) se prueba qué fechas cubre. No se ha supuesto nada sobre el comportamiento asintótico de T.
