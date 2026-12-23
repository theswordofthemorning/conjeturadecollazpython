import CodexBPeriodoPropio

/- Codex B · En la llegada por 33279, el margen se agota al
   consumir cinco unidades de 14 o al encontrar un solo exceso
   de peso. Todos los prefijos que conservan el margen son de once. -/
namespace CodexBPrefijoDeOnce
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBNudoCorto CodexBUltimoBrazo
open CodexBTextoDeUves CodexBFilasDeLectura
open CodexBNudoDeV (En origen)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r t x y z a b w n k : ℕ} {L K : List Pieza} {d : Pieza}

def Debil (L : List Pieza) := total L=9*largo L

theorem una (h : enlace d x y) :
    9*paso d≤precio d ∧ (precio d=9*paso d ↔ peso 16 (x%589824)=11) := by
  cases d with
  | una r s =>
    rw [enlace] at h
    have u := (CodexBOrdenDeEntradas.peso_breve h).2
    have := (CodexBIntermedioNecesario.necesario h).1
    rw [h.1.2,paso,precio,CodexBCorteCatorce.tritos];omega
  | dos r s =>
    rw [enlace] at h
    have := (CodexBCincoPuertas.ancho h.1).1
    rw [h.1.2,paso,precio,CodexBNudoCorto.h];omega

theorem coste (h : lee L x y) : 9*largo L≤total L := by
  induction L generalizing x with
  | nil => rw [largo,total]
  | cons d L ih =>
    obtain ⟨z,g,u⟩ : ∃ z, enlace d x z ∧ lee L z y := h
    rw [largo,total,mul_add]
    exact Nat.add_le_add (una g).1 (ih u)

theorem paso_inicial (p : enlace d x y) (q : lee L y z) :
    Debil (d::L) ↔ peso 16 (x%589824)=11 ∧ Debil L := by
  obtain ⟨h,e⟩ := una p
  have := coste q
  rw [Debil,largo,total,←e,Debil];omega

theorem suma (L K : List Pieza) :
    largo (L++K)=largo L+largo K ∧ total (L++K)=total L+total K := by
  induction L with
  | nil => simp [largo,total]
  | cons d L ih => simp [largo,total,ih.1,ih.2,add_assoc]

theorem limite (p : En r a) (h : 4*iterar 16 a=9*V b+14) (q : Nudo t 33279 w b) :
    peso 16 r≤peso 16 t+2 ∧ 13≤peso 16 r ∧ peso 16 r≤14 := by
  have i := (CodexBCincoPuertas.ancho q.1).1
  have g := (alzar 16 (a%65536) (a/65536)).2
  rw [show 2^16=65536 by decide,Nat.mod_add_div] at g
  have f : peso 16 a=peso 16 r := by rw [origen p,traslada _ le_rfl]
  rcases CodexBCortesDeRama.pares p h q with ⟨e,u⟩|⟨e,u⟩|⟨e,u⟩
  · rw [e,show peso 16 5147=13 by decide +kernel] at g;omega
  · have j := CodexBPesoDeBifurcacion.doce q.1 u
    rw [origen q.1,traslada _ le_rfl] at j
    rw [e,show peso 16 28415=14 by decide +kernel] at g;omega
  rw [e,show peso 16 31847=13 by decide +kernel] at g;omega

theorem frontera (i : n≤6) (j : 9*n+8≤k) :
    3^k<2^(14*(n+1)) ↔ n≤4 ∧ k=9*n+8 := by
  constructor
  · intro h
    have u : k<9*n+9 := by
      by_contra! l
      have := (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) l).trans_lt h
      interval_cases n <;> exact absurd this (by decide)
    have e : k=9*n+8 := by omega
    subst k
    exact ⟨by by_contra! b;interval_cases n <;> exact absurd h (by decide),rfl⟩
  rintro ⟨l,rfl⟩
  interval_cases n <;> decide

end CodexBPrefijoDeOnce
#print axioms CodexBPrefijoDeOnce.coste
#print axioms CodexBPrefijoDeOnce.paso_inicial
#print axioms CodexBPrefijoDeOnce.limite
#print axioms CodexBPrefijoDeOnce.frontera
