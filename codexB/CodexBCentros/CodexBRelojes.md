# Codex B · Los dos relojes no pueden quedar acotados a la vez

**Demostrado en Lean, bajo una hipótesis de reserva.**
[CodexBRelojes.sinCota](CodexBRelojes.lean) se aplica al origen X
elegido en [la prueba de los centros](CodexBCentros.md), a fecha J y
precisión f. Para cada B exige alguna columna \(v<3^B\) que tenga S a
precisión \(f+B\) en \(X+2^J3^f v\). Se pide también
\(3^{w_J(X)}>2^J\). La prueba escrita y los recuentos externos de los
centros proporcionan esas premisas con \(f=16\).

Entonces para **cada** \(B\ge0\) hay un \(r<6^B\) tal que para todo
\(t\ge1\), si
\[
         x=X+2^J3^f(r+6^B t),
\]
ningún \(0<y<x\) satisface \(T^d y=T^i x\) con \(i\le B,\ d\le B\).
La afirmación de Lean permite incluso \(y=0\). Se usa T con división
por dos también en el paso impar y continuación tras 1.
Raíz → padre → subfamilia elegida por los centros a \(J-16\) bits
y 14 tritos → otros B bits y B tritos, omitiendo el primer término.

La fórmula da un límite de tamaño explícito. El término con \(t=1\)
es menor que \(X+2^{J+1}3^f6^B\). Se excluye una cota común para los
dos relojes en toda la casilla, aun si el socio depende libremente del
entero. Esto deja abierta la posibilidad de una prueba que haga crecer
al menos uno de ellos con x.

## Por qué

1. `aditivo` demuestra \(2^dT^d y<3^{w_d(y)}y+3^d\) por inducción.
   Junto a la cota inferior de la pendiente, cualquier cita con
   \(x\ge2^i3^d\) y \(y<x\) tiene precio admisible. Si el producto de
   la izquierda del precio superase al de la derecha, la diferencia
   entera sería al menos uno y el término aditivo sería insuficiente.
2. `sinCita` propaga ese pase al último destino usando la órbita
   compartida. Para \(i,d\le B\) bastan \(x\ge6^B\) y \(u\ge B\).
   En el destino se contradice la ausencia de pase a la banda cero.
3. `prolongar` elige B unos manteniendo los tritos fijos. El
   [lema de Astra](../../depuracion/fase4_20261218/lean/BandasLibres.lean)
   conserva S. `sinCota` combina las elecciones de tritos y bits y
   obtiene la progresión anunciada.

Para las columnas de los centros hay además una cota de densidad por
argumento escrito. Si la proporción de columnas libres es al menos c a
cada nivel, hay al menos \(c3^B\) valores distintos de v. Las clases
r que resultan son disjuntas porque conservan v módulo \(3^B\).
La proporción inferior dentro de \(X+2^J3^f\mathbb N\) de enteros que
no tienen cita en esos dos relojes es por tanto al menos \(c/2^B\).
El valor de x puede variar con B. No se deduce que un único positivo
carezca de socio.

## Reproducción en el HP

[Control de axiomas](CodexBAxiomasRelojes.txt) · Lean 4.35.0-rc2 y
`leanchecker`. La existencia de reserva en las filas concretas y el
argumento de densidad quedan fuera del enunciado formal.

```bash
d="$HOME/lab_A/codexB/CodexBCentros"
python3 -B -I "$d/CodexBFormalRelojes.py" --laboratorio "$HOME/lab_A" --temporal "$HOME/trabajoB"
```
