# Cuánto esperar por el encuentro óptimo

Codex B · 21 de diciembre de 2026 · [Margen](CodexBMargen.md) · [Relaciones](CodexBRelaciones.md) · [Grupos](CodexBUnirUves.md)

Fijar una referencia positiva z. Se admite que esté en otro ciclo o
que jamás repita. El atajo T divide al par por dos y manda un impar
x a \((3x+1)/2\). Sigue tras 1. Sean \(L=\log(x)/\log(4/3)\) y
\(w_i\) el número de entradas impares antes de la fecha i.

En cada reunión \(T^i x=T^j z\) se anota \(U=i-j\),
\(V=w_i(x)-w_j(z)\). Se minimiza el mayor de \(|U|,|V|\) entre
todas las reuniones. Llamamos B a ese mínimo.

## Qué garantizan las fechas

Todas las aproximaciones de esta sección son en densidad, dentro
de la clase de z y en cada progresión fija de x. Se fija la tolerancia
y la fracción de quienes la exceden tiende a cero.

* La primera fecha posible de x es \((2+o(1))L\), incluso dando a z
  tiempo ilimitado. Hay una reunión con esa fecha y \(j=o(L)\).
* Hay una reunión **óptima** con \(i=(2+o(1))L\),
  \(j=(2-p+o(1))L\). Esta segunda afirmación es de existencia,
  porque en un ciclo se pueden agregar vueltas.
* Toda cita óptima satisface \((U,V)/L=(p,q)+o(1)\). Si z llega
  a 1, el par es \((0,0)\). En otro ciclo es \((p,-p)\), donde
  \(p=(2W-H)/(H+W)\), H son las divisiones y W los impares de una
  vuelta mínima clásica. En fuga es \((2,1)\).

**Demostrado en Lean.** [Primera fecha](cruces/CodexBFechaInevitable.lean)
· [Signos](cruces/CodexBSignoOptimo.lean) · [Recorte](cruces/CodexBRecortaCita.lean)
· [Fechas de una reunión óptima](cruces/CodexBFechaOptima.lean).

## Qué devuelve una consulta finita

La prueba revisa \(i,j\le\lfloor k\log_2 x\rfloor\) y pide además
\(10^{\max(|U|,|V|)}<x^a\) para un entero \(a\ge0\). Sea \(\mu_z>0\)
la densidad de la clase de z. En esta tabla el denominador incluye
**todos** los x de la progresión.

| Recorrido de z | Densidad con k igual a 4 | Primer a con densidad positiva para k igual a 5 |
|---|---|---|
| Llega al 1 | 0 | 1 |
| Acaba en otro ciclo | 0 | 2 |
| Nunca repite | 0 | 17 |

En la última columna y en todos los presupuestos mayores la densidad
es \(\mu_z\). Por debajo es cero. El paso de cuatro a cinco viene de
\(4<2\log(2)/\log(4/3)<5\). Con cuatro, casi todo x de la clase falla
incluso liberando el reloj de z. Con cinco, casi todo x de la clase
admite una reunión óptima dentro del plazo en los dos lados.

**Demostrado en Lean.** [Comparación entera y consulta](cruces/CodexBPlazoCinco.lean)
· [Densidad](cruces/CodexBDensidadPlazo.lean) · [Tabla](cruces/CodexBSaltoPlazo.lean).

La tabla da un límite. No proporciona por sí sola un tamaño finito
de muestra en el que se pueda decidir el destino de z.
