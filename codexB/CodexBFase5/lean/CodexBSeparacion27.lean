import CodexBPrimeraDensa

/- Codex B · Una subfamilia entera del padre 27 en que ambos primeros
   relojes libres marcan 1. Con cualquier techo desde el retiro hasta
   C veces el origen, el primer encuentro permitido marca 59. Las dos
   reglas de altura conservan la vuelta de diez pasos. -/
namespace CodexBSeparacion27
open Salidas CodexBPrecioTecho CodexBPrimeraAcotada CodexBVisita CodexBFila
open CodexBPrimeraDensa CodexBRamasCaja CodexBRectas CodexBBarrera27 CodexBTecho27
open CodexBLeyVuelta CodexBPeriodoPrecio CodexBInversaLocal CodexBPotencialCaja
open IgualdadIdentitaria
variable {K C i x v t : ℕ}

def Separa (x C i : ℕ) : Prop :=
  Admite x ∧ x%589824=27 ∧ Periodo x 10 ∧ Exacto x 10 ∧
  Primera x 1 ∧ Primero x 1 ∧ (∃ y, 0<y ∧ y<x ∧ iterar i y=iterar 1 x) ∧
  ∃ P, Retiro x P ∧ P≤171*x ∧ ∀ b, P≤b → b≤C*x → PrimeroBajo x 59 b

theorem ejemplo (g : 171≤C) (h : 60*C≤K) :
    ∃ v i, 0<v ∧ i≤12*(K+1)+4 ∧ ∀ j, Separa (miembro 27 59 K v j) C i := by
  obtain ⟨v,n,p,l,u⟩ := subfamilia (by decide : 27%2=1 ∧ 27%3≠2) (by decide : 0<59)
    (by omega : 0<K)
  refine ⟨v,n,p,l,?_⟩
  intro j
  let t := v+3^(espera K)*j
  have o : 0<t := by unfold t;omega
  obtain ⟨q,_,r,s,w⟩ := u j
  have m := CodexBTecho27.nombre (by omega : 17≤K) t
  let P := valor cumbre (param K t)
  have a : Retiro (X K t) P := by
    rw [m]
    exact ⟨_,anterior (x:=cumbre) (by decide) _,CodexBRetiro27.pierde _⟩
  change Separa (X K t) C n
  exact ⟨q,by rw [m];exact (CodexBVuelta27.padre _).2,
    by rw [m];exact (CodexBVuelta27.periodo _).1,
    by rw [m];exact (CodexBVuelta27.periodo _).2,
    r,s,w,P,a,by rw [m];exact CodexBRetiro27.superior _,
    fun _ e d=>CodexBTecho27.fecha o g h e d⟩

theorem cualquier_clase (q : 0<x) (u : 0<K) (N : ℕ) :
    ∃ j, N<j ∧ Identicos x (miembro 27 59 K v j) := by
  have p := (CodexBPrimeraDensa.admite (show Admite 27 from ⟨rfl,by decide⟩) (J:=59)
    (by decide) u (v+3^(espera K)*0)).1
  obtain ⟨j,w,y,_⟩ := CodexBProgresionesL.cualquier_clase p (J:=59) (K:=K+espera K)
    (by decide) (by omega) q N
  refine ⟨j,w,?_⟩
  rw [←Nat.zero_add j,suma]
  exact y

theorem altura (s : Separa x C i) (g : 171≤C)
    {y k j : ℕ} (p : 0<y) (u : y<x) (t : j<59) (e : iterar k y=iterar j x) :
    ∃ a≤k, C*x < iterar a y := by
  obtain ⟨_,_,_,_,_,_,_,P,_,l,w⟩ := s
  by_contra! h
  exact (w (C*x) (l.trans (Nat.mul_le_mul_right _ g)) le_rfl).2 _ t ⟨y,k,p,u,e,h⟩

end CodexBSeparacion27

#print axioms CodexBSeparacion27.ejemplo
#print axioms CodexBSeparacion27.cualquier_clase
#print axioms CodexBSeparacion27.altura
