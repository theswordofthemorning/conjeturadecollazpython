# Ratón, Leonas, Cigarras y Vicuñas · Tres fechas para todas las prolongaciones

16 de diciembre de 2026 · C118, B109 y A108 · [Tramos](TramoComun.lean) · [Reloj](TresFechas.lean) · [Perfil](SincroniaHuellas.lean) · [Evidencia](evidencia_sincronia.txt)

## Resultado

Para T positivo, par a x/2 e impar a (3x+1)/2, incluso tras 1, fijar la red de lados 9k+2 y 81k+20 para k<L y fechas 0…H. Sea B el conjunto de terminales de una componente. Se conservan todas las hojas S(a) obtenidas por bajadas P,D,R,V. Si algún lado de B añade un terminal exterior, **todos sus lados pasan por un mismo valor Z=27n+20** después de H. Para cada lado x existen tres fechas I<J≤K tales que la huella acumulada, incluyendo B, se obtiene exactamente así para todo plazo h.

| Condición | Conjunto que se incorpora por unión |
|---|---|
| Siempre | B |
| I≤h | S(w), con w=18n+13 |
| J≤h | S(Z) |
| K≤h | Todas las S(Tˡ(Z)) con 0≤l≤h−K |

I es la primera salida. J puede no aportar hojas nuevas. K es la primera visita ordinaria a Z. A partir de K se sigue literalmente la misma órbita. Dos lados pueden cruzar antes. Las fechas no requieren suponer llegada a 1.

## Justificación

Por [prolongación total](PROLONGACION_TOTAL.md) todos los lados acaban saliendo si sale alguno. Sea a=Tᴵ⁻¹(x). La [regla de salida](SALIDA_TERMINAL.md) reduce a mediante d aplicaciones de 16k+3 ↦ 6k+1 hasta 16n+11 o 32n+23. En el primer caso poner u=0 y en el segundo u=1. El índice n es único para la componente. En la primera salida S(T(a))=S(a)∪S(w). Por tanto se incorpora S(w). Además S(Z) contiene S(w) por R, de modo que Z no apareció antes de I.

Cada aplicación recursiva deja en la trayectoria posterior a la salida el tramo

    24k+5 → 36k+8 → 18k+4 → 9k+2 = T(6k+1).

Son tres pasos con dos entradas pares. En ninguno aparecen hojas nuevas, pues la primera entrada es 1 módulo 4 y las siguientes son pares. Tras los d tramos queda el caso de [las dos ramas del regreso](ETIQUETAS_REGRESO.md), ahora desde la salida de un lado arbitrario. Poner c=24n+17.

| u | Órbita desde I+3d | J | K |
|---|---|---|---|
| 0 | c → 2w → w → Z | I+3d+3 | I+3d+3 |
| 1 | 2c+1 → 72n+53 → 4Z → 2Z → Z | I+3d+1 | I+3d+4 |

En la segunda fila S(72n+53)=S(2c+1)∪S(Z) por la identidad de 16k+3 aplicada con k=3n+2. De ahí el adelanto de tres fechas en J. Los otros pasos de esa fila no aportan hojas. En ambos casos el tramo de I a K tiene 2d+u+1 entradas pares. [Fechas](TresFechas.lean) comprueba además la ausencia de Z desde I hasta antes de K.

Conocido el primer corte de salida, sólo hay que conservar tres fechas por lado. Los [restos módulo 3](DOS_REPRESENTANTES.md) permiten quedarse con dos lados por componente.
