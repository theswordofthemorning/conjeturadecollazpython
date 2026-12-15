# Ratón y Leonas · Todas las visitas tras una racha larga

15 de diciembre de 2026 · [Meseta](MESETA_UNIVERSAL.md) · [Aplicación a PIPI](NIVELES_PIP.md) · [Criterio en Lean](SalidaUniversal.lean) · [Control](evidencia_salida_universal.txt)

**Tras cualquier corte H, si la racha impar siguiente es lo bastante larga, una lista finita de sitios decide la existencia de una visita afín al final del tramo elegido.** Su longitud depende de cuántos pares se vieron antes y después de la racha. La racha puede alargarse sin aumentar la lista. No se presupone que exista una visita.

## Enunciado

Para n entero positivo, T divide los pares por dos y lleva un impar a (3n+1)/2. Se continúa tras el 1. El peso wᵢ(n) cuenta las entradas impares desde 0 hasta i−1. Usar [Listo y F](MESETA_UNIVERSAL.md#qué-visita-se-admite). En el corte H fijar

    B=H−w_H(n),   p=w_H(n)+2,   Tᴴ(n)+1=2ˢq,   x=T^(H+s)(n)=3ˢq−1.

El entero q puede ser par. Se miran otras h entradas a partir de x, con u=wₕ(x), E=h−u y A=max(0,E−1). Se admite h=0. Basta la cota

    s>A,   (3/2)^(s−A)>3^(B+1+A).

Entonces hay F en H+s+h si y sólo si existe un nivel natural L entre max(0,s−E) y s+B+1 que satisface las tres condiciones siguientes para y=3ᴸq−1.

1. En el corte H+s hay Listo para y y exponente p+L. Es decir, algún 0<m<n llega a y en j pasos, f=wⱼ(m)≤p+L y 2ʲ3^(p+L−f)≤9·2^(H+s).
2. Tʰ(y)=Tʰ(x).
3. L+wₕ(y)=s+u.

Así se mira el encuentro en la copa y también el peso que exige la fórmula para el mismo origen. Con B=7 y E≤20 basta s≥93. Con E≤1 bastan 22. Son cotas suficientes.

## Recuperar cada visitante

La suficiencia se obtiene prolongando las dos trayectorias h pasos. Para la necesidad, tomar una visita de reloj J al final, con exponente p+s+u. El presupuesto exige J≥h. En efecto, si J<h, cambiar h−J factores de tres por doses en la desigualdad de coste, usando w_J(m)≤J, da 3^(p+s)≤9·2^(H+s)·3ᴱ. Esto implicaría (3/2)ˢ≤(2/3)ᴴ·3^(B+E)≤3^(B+1+A), imposible.

Escribir J=j+h, t=Tʲ(m), v=wₕ(t), L=s+u−v, f=wⱼ(m) y e=j−f. Como s≥E, L≥0. Al quitar h pasos se obtiene el presupuesto del punto 1 con destino t. Sustituir los treses por doses da

    e+p+L≤H+s+3,   e≤B+1+v−u,   L≤s+B+1.

Queda demostrar que t+1=z, con z=3ᴸq. Suponer D=|t+1−z| positivo. Por [errorPares](RigidezDemora.lean), el exceso de 2ʰ(Tʰ(x)+1) sobre 3ᵘ(x+1) está entre 0 y 3ᵘ(2ᴱ−1). Para E≥1 se tiene 2ᴱ−1≤3^(E−1) por inducción. Por tanto para cualquier entrada el exceso es a lo sumo 3^max(0,h−1). Los sitios finales coinciden y 3ᵛz=3ᵘ(x+1). Tomando R=max(u,h−1) se obtiene

    3ᵛD≤3ᴿ,   v≤R,   R−u=A,   e≤B+1+A.

Por [lejos](RigidezSalida.lean), con c=min(f,L), se cumple 3ᶜ≤2ᶜ·3ᵉD. Si c=L resulta (3/2)ᴸ≤3^(e+R−v)≤3^(B+1+A) aunque L≥s−A. Si c=f se multiplica por el coste para cancelar f y luego se aplica L+v=s+u. Resulta

    2ᵉ·3^(p+s)≤9·2^(H+s)·3^(e+A).

Esto implica (3/2)ˢ≤(3/2)^(e−H)·3^(B+A)≤(3/2)^(1+A)·3^(B+A), también imposible. Por tanto D=0. Se recuperan el mismo m y su reloj, incluso si se había omitido el orden m<n al empezar la inversión.

## Alcance y bordes

Lean 4.32.2 comprueba [el presupuesto](CosteSalidaUniversal.lean) y [la equivalencia](SalidaUniversal.lean), con propext, Classical.choice y Quot.sound en `#print axioms criterio`. La cota cuenta pares y se aplica a cualquier peso inicial. El paso que uniformiza el error pierde información sobre el orden de esos pares.

    python3 -B control_salida_universal.py --inicial 5 --final 4

El [control por inversión](control_salida_universal.py) compara los conjuntos de ternas (m,J,pendiente) para cada prefijo de hasta cinco pasos y cada salida de hasta cuatro pasos. En el umbral coincidieron las 46847 visitas de 1953 clases. Una entrada antes tampoco hubo discrepancias en el ensayo. Al quitar la hipótesis hay fallos. Para n=9, H=0, s=1, h=3 se tiene x=14. El 7 visita el sitio 17 en dos pasos, con pendiente 108. Ningún nivel reúne a un menor por el procedimiento de la lista. Este ejemplo limita el criterio y deja intacta la conjetura.
