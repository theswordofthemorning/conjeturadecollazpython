# Codex B · Ancho de los enteros al prolongar el corte de 34 a 38

20 de diciembre de 2026 · HP · [F4-254](../../depuracion/fase4_20261218/CORTE_TERNARIO.md)
· [Control de Astra](../../depuracion/fase4_20261218/control/firmasLargas.cpp)

Raíz → cinco padres de cabecera 65535 → prefijos de 18 a 22 bits
del parámetro t. El control se hace antes de las columnas ternarias.

**Ejemplo comprobado en Lean.** Al aplicar directamente el código de
34 en el prefijo de unos de fecha 35, \(x=2^{35}-1\) y \(Z=3^{35}-1\).
Con destino \(R=3Z+2=3^{36}-1\), al deshacer nueve pasos antes del
primer impar inverso incluido, el cociente
\[
 (2^9R-1)/3=25616151090687849813>2^{64}
\]
excede el ancho de la variable original. Es una rama intermedia de
la enumeración. La primera copia ensayada, que delegaba en
semillasCorte.cpp, disparaba su comprobación de anchura.

**Prueba escrita con las desigualdades en [Lean](CodexBAncho.lean).**
Antes de la división, si quedan \(s+1\) impares, el valor y cumple
\(y<3^{s+1}2^d\). Para el salto k se exige \(d+k+s\le47\).
Luego \(y2^k<3^{48}<2^{77}\) y el nuevo valor es menor que
\(3^s2^{d+k}\), lo que conserva la hipótesis. Cuando ya no quedan
impares el valor es menor que \(2^{47}\). Los multiplicadores de la
tabla hasta \(3^{40}\) caben en 64 bits. Estas cotas justifican el
ancho en las operaciones señaladas. Lean no verifica el ejecutable.

**Contraste externo.** El código de Astra con inversión propia
en 128 bits y una [copia de la rutina de 34](CodexBAmpliar.py)
que amplía el argumento de la recursión dieron las mismas firmas.
En cada cálculo se contrastan asimismo con el avance por bandas.
El [ensayo](CodexBPrueba.py) toma 8192 índices por corte con semilla
fija, añade los extremos y los vecinos de un bit del prefijo de unos,
y filtra por \(3^{w_i}>2^i\). Son [37411 casos](CodexBPrueba.txt)
entre los cinco cortes. Las entradas ficticias 1, 1, 0 se usan
sólo para que el lector acepte los prefijos. No son cuentas de
continuaciones ni intervienen en la cobertura de ningún padre.

[Reproducción local](CodexBRepetir.sh) desde un directorio nuevo.

```bash
bash "$HOME/lab_A/codexB/CodexBLargas/CodexBRepetir.sh" \
    "$HOME/lab_A" "$HOME/trabajoB/controlLargasB01"
```
