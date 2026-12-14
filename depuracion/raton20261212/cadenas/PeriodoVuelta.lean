/- Aplicar dos veces el mismo precio permite cambiar la fase sin
   suponer que el mínimo esté al principio de una pieza. -/
import RecortarLectura
namespace Camaleonas.Repeticiones
open Salidas Huecos Finset PasoGiro Intervalos Subespacios TresUnos
variable {x n k i : ℕ} {S : Finset Parte} {M : ℝ}

theorem abierta_vuelta (hc : CicloPropio n x) (hk : k≤n)
    (hl : Lectura (iterar i x) k S) : Abierta (iterar i x) S := by
  intro p h ht
  have hp := hl.palabras p h
  have := hp.fin
  have hr := hc.rotacion hp.positivo (by omega)
  have hh := (girar_sin_tope hr (i+p.a)).1.distinta
  rw [←sumar,show p.h+(i+p.a)=i+(p.a+p.h) by omega] at hh
  rw [←sumar,←sumar]
  exact hh

def bitsVuelta (n : ℕ) := 15*(n.log2+1)

theorem origen (hR : CotaRhin) (hc : CicloPropio n x) :
    ∃ i<n, iterar i x<2^(bitsVuelta n) := by
  have := hc.largo
  obtain ⟨i,hi,hm⟩ := indice_minimo (by omega) hc.vuelta
  have hg := (girar_sin_tope (hc.rotacion (by decide : 0<1) (by omega)) i).1
  have hu := minimo_por_rhin hR hc.largo (iterado_positivo hc.positivo i) hg.vuelta hm
  have ht := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=n)) (by decide : 15≠0)
  rw [←pow_mul,mul_comm _ 15] at ht
  exact ⟨i,hi,hu.trans_lt ht⟩

theorem coste_vuelta (hf : PrecioFijo) (hR : CotaRhin) (hm : 0≤M) :
    ∃ D : ℝ, 0≤D ∧ ∀ {x n H : ℕ} {S : Finset Parte}, CicloPropio n x →
      Lectura x n S → (∀ p ∈ S, p.h≤H) →
      M*masa (bitsVuelta n+H) n ≤ (S.card:ℝ)+D := by
  obtain ⟨D,hD,hp⟩ := tope hf (show 0≤2*M by positivity)
  refine ⟨D,hD,?_⟩
  intro x n H S hc hl he
  obtain ⟨i,hi,hb⟩ := origen hR hc
  have h1 := restriccion (u:=i) (k:=n-i) hl (by omega)
  have h2 := restriccion (u:=0) (k:=i) hl (by omega)
  have hh := hp (iterado_positivo hc.positivo i) hb h1
    (abierta_vuelta hc (by omega) h1) (recorte_tope he _ _)
  have hb' := salida_bits hb (n-i)
  rw [←sumar,Nat.add_sub_of_le hi.le,hc.vuelta] at hb'
  have ht := hp (show 0 < iterar 0 x from hc.positivo) hb' h2
    (abierta_vuelta hc (by omega) h2) (recorte_tope he _ _)
  rw [show bitsVuelta n+(n-i)+H=bitsVuelta n+H+(n-i) by omega] at ht
  have hw := suma_partir (bitsVuelta n+H) (n-i) i (fun _ => 1)
  rw [Nat.sub_add_cancel hi.le] at hw
  change masa _ n=masa _ (n-i)+masa _ i at hw
  have hu : ((cortar S i (n-i)).card:ℝ)≤S.card := by exact_mod_cast cantidad S i (n-i)
  have hv : ((cortar S 0 i).card:ℝ)≤S.card := by exact_mod_cast cantidad S 0 i
  rw [hw]
  linarith

#check coste_vuelta
#print axioms abierta_vuelta
#print axioms origen
#print axioms coste_vuelta
end Camaleonas.Repeticiones
