import CodexBSelloDeEntrada

/- Codex B · Correspondencia de las llegadas cortas a las clases
   tres y siete. El cambio del padre emisor depende sólo de su peso. -/
namespace CodexBCambiaTresSiete
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBCuentaCatorce CodexBDosExcepciones
open CodexBCorteCatorce (Envia tritos)
open CodexBSelloDeEntrada
variable {r s t m n i j x y : ℕ}

def Parecidas (i j : ℕ) := i=j ∨ (i=3 ∧ j=7) ∨ (i=7 ∧ j=3)
def paso (m : ℕ) := if peso 16 m=11 then 119808 else if peso 16 m=12 then 433152 else 340992

def Vale (m n i j : ℕ) :=
  n∈fuente ∧ Envia n j ∧ tritos n=tritos m ∧
    corto m i%3^(tritos m+3)=corto n j%3^(tritos m+3)
instance (m n i j : ℕ) : Decidable (Vale m n i j) := by unfold Vale;infer_instance

def control (m : ℕ) :=
    (Envia m 3 → Vale m ((m+paso m)%589824) 3 7) ∧
    (Envia m 7 → Vale m ((m+(589824-paso m))%589824) 7 3)
instance (m : ℕ) : Decidable (control m) := by unfold control;infer_instance

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 59000 in
theorem verificada : fuente.all (fun m=>decide (control m))=true := by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes fuente
theorem simetria (p : Parecidas i j) : Parecidas j i := by unfold Parecidas at *;omega

theorem cambia (p : m∈fuente) (g : Envia m i) (h : Parecidas i j) :
    ∃ n, Vale m n i j := by
  have e := of_decide_eq_true (List.all_eq_true.mp verificada _ p)
  rcases h with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨m,p,g,rfl,rfl⟩
  · exact ⟨_,e.1 g⟩
  exact ⟨_,e.2 g⟩

theorem reemplaza (p : Cita m s 14 x y) (h : Parecidas (s%9) (t%9)) :
    ∃ n, Padre n ∧ Envia n (t%9) ∧ tritos n=tritos m ∧
      corto m s ≡ corto n t [MOD 3^(tritos m+3)] := by
  have u := CodexBIntermedioNecesario.necesario p
  obtain ⟨n,a,b,c,d⟩ := cambia (CodexBRestosDeEntrada.sube p.1.1 u) u h
  rw [fuente,List.mem_filter] at a
  simp only [corto,ajuste,Nat.mod_mod] at d
  exact ⟨n,a.1,b,c,d⟩

end CodexBCambiaTresSiete
#print axioms CodexBCambiaTresSiete.verificada
#print axioms CodexBCambiaTresSiete.cambia
#print axioms CodexBCambiaTresSiete.reemplaza
