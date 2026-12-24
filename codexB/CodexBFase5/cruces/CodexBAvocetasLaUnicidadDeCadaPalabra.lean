import CodexBAvocetasTodaPalabraOrdenadaSeRealiza

/- Codex B · R1223 · Avocetas. Entre los índices del piso hay una biyección con las palabras ordenadas, si se especifican las cantidades de pares e impares. -/
namespace CodexBAvocetasLaUnicidadDeCadaPalabra
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaVentanaDeLasCopias (valor)
open CodexBAvocetasElNumeroDeCopiasQuePermanecen (copias)
variable {l₁ l₂ l₃ : List ℕ} {c₀ c₁ c₂ c₃ : ℤ}
open CodexBAvocetasLeerLosImparesEnOrdenInverso (pares orden palabra suma reduce longitud ordenada constante formula)
open CodexBAvocetasUnCambioDeEstadoPorImpar (lee cambio balance quita lectura)
open CodexBAvocetasLaDivisibilidadDeLaDiferencia (comparar)
open CodexBAvocetasLasCotasDelComparador (Cabe inicial cabe acotado entre parcial)
open CodexBAvocetasLaFirmaDelSufijo (Paso elige sube)
open CodexBAvocetasTodaPalabraOrdenadaSeRealiza (Realiza existe)
open CodexBAvocetasLaDivisibilidadDeLaDiferencia (retira)

theorem firma (h : Realiza s l₁ i) :
    Firma (s+l₁.length) i l₁.length (iterar (s+l₁.length) i) := by
  have l := longitud (s+l₁.length) i
  rw [h.2] at l
  exact ⟨h.1,l.symm,rfl⟩

theorem original (f : Firma d i w y) :
    Realiza (d-w) (palabra d i) i := by
  have b := pocos d i
  rw [f.cuenta] at b
  rw [Realiza,longitud,f.cuenta,Nat.sub_add_cancel b]
  exact ⟨f.bajo,rfl⟩

theorem misma (l : List ℕ) : lee l l 0=some 0 := by
  rw [lectura rfl,balance]
  simp

theorem unica (h : Realiza s l₁ i) (g : Realiza s l₁ j) : i=j := by
  have b := comparar (firma h) (firma g) (c₀:=0)
  rw [h.2,g.2] at b
  have y := (b.mp (misma _)).2
  omega

theorem una (g : orden s l₁) : ∃! i, Realiza s l₁ i := by
  obtain ⟨i,h⟩ := existe g
  exact ⟨i,h,fun _ f=>unica f h⟩

theorem prueba (f : Realiza s l₁ i) (g : Realiza s l₂ j) (h : l₁.length=l₂.length) :
    lee l₁ l₂ 0=some c₀ ↔
      Firma (s+l₁.length) j l₁.length (iterar (s+l₁.length) i) ∧ c₀=(j:ℤ)-i := by
  have v := firma g
  have t := g.2
  rw [←h] at v t
  have u := comparar (firma f) v (c₀:=c₀)
  rw [f.2,t] at u
  rw [u]
  exact and_congr_left fun _=>⟨fun e=>by rw [e];exact v,fun e=>e.valor.symm⟩

end CodexBAvocetasLaUnicidadDeCadaPalabra
#print axioms CodexBAvocetasLaUnicidadDeCadaPalabra.firma
#print axioms CodexBAvocetasLaUnicidadDeCadaPalabra.original
#print axioms CodexBAvocetasLaUnicidadDeCadaPalabra.misma
#print axioms CodexBAvocetasLaUnicidadDeCadaPalabra.unica
#print axioms CodexBAvocetasLaUnicidadDeCadaPalabra.una
#print axioms CodexBAvocetasLaUnicidadDeCadaPalabra.prueba
