# Avocetas · Control de las dos clases de distancias impares

Codex B · [Empates finales](CodexBAvocetasUltimosEmpates.md)
· [Primer programa](control/CodexBAvocetasDistanciasImpares.py)
· [Contraste](control/CodexBAvocetasContrasteDistanciasImpares.py)
· [CSV](evidencia/CodexBAvocetasDistanciasImpares.csv).

En el lector del mapa abreviado \(T\), partir de pesos iguales,
\(D\equiv3,5\bmod6\), \(0<D\le49\,160\) y fase normalizada en
\([2,3)\). Se exige que el peso del vecino nunca sea menor que
el de la guía antes de la primera reunión a igual peso.

Los dos recorridos enteros coinciden en 16 386 distancias,
1 128 886 transiciones y 81 276 descartes por peso. El máximo fue
1 142 pasos en \(D=16\,557\). Se conservaron las dos reuniones de
control, nueve en 32 pasos y once en 37. La profundidad 768 dejó
una rama pendiente en \(D=12\,581\). Sólo se guarda el recorrido
completo.

El primer programa divide intervalos racionales según el siguiente
bit de la guía y actualiza la potencia y la distancia corregida.
El segundo parte de los cortes de fase de todos los pesos, extiende
los restos binarios mínimos y compara las dos visitas naturales.
Ambos terminan con error si se alcanza el límite con trabajo pendiente.

```sh
python3 -I -B control/CodexBAvocetasDistanciasImpares.py --distancias 3 9 11 23 12287 24575 36863 49160 --pasos 8192 --salida /tmp/impares.csv
cmp /tmp/impares.csv evidencia/CodexBAvocetasDistanciasImpares.csv
python3 -I -B control/CodexBAvocetasContrasteDistanciasImpares.py --censo /tmp/impares.csv --pasos 1200
```

[R2080](cruces/CodexBAvocetasCadaSeisDistanciasBastaLeerDos.lean) permite unir certificados de bloques de seis. [R2081](cruces/CodexBAvocetasLosDosRestosSeMiranPorTramosCortos.lean) acredita
`Paquete 1152 0 1023` en el núcleo, para los índices \(0\le k\le1023\)
de las distancias \(6k+3,6k+5\). Las dos excepciones tienen certificados
separados en [R2076](cruces/CodexBAvocetasLosDosImparesDistinguidosEnUnEmpateInterior.lean). Falta completar el resto del filtro en Lean.
