import ColisionSeis

/-! Primera progresión del piloto con una aportación de seis impares
posterior al paso 16 y ajena a la obtenida con dos. -/
namespace PrimeraSeis
open Salidas Reinicios FechaImpar CuatroImpares IdentidadBase
open AdelantoImpar PilotoSeis ColisionSeis
set_option maxHeartbeats 140000000
set_option maxRecDepth 4096

def A (v : Nat) := 1825774398+43486543872*v
def B (v : Nat) := 23506265502+43486543872*v
def M (v : Nat) := 756331146877951+2^54*v

theorem sitio (v : Nat) :
    iterar 45 (n (A v))=2100565048834964+3^35*v ∧ peso 45 (n (A v))=29 := by
  have a := alzar 45 1076885558738335 (729*v)
  rw [show iterar 45 1076885558738335=2100565048834964 by decide +kernel,
      show peso 45 1076885558738335=29 by decide +kernel] at a
  rw [show n (A v)=1076885558738335+2^45*(729*v) by unfold n A; omega]
  omega

theorem testigo (v : Nat) :
    0<M v ∧ M v<n (A v) ∧ 729*M v+1241=512*n (A v) ∧
    iterar 54 (M v)=iterar 45 (n (A v)) ∧ peso 54 (M v)=peso 45 (n (A v))+6 := by
  have b := alzar 54 756331146877951 v
  rw [show iterar 54 756331146877951=2100565048834964 by decide +kernel,
      show peso 54 756331146877951=35 by decide +kernel] at b
  rw [(sitio v).1,(sitio v).2]
  unfold n A M
  omega

theorem descuento (v : Nat) : Llega (n (B v)) 45 2 := by
  have a := alzar 45 13864559543664031 (729*v)
  have b := alzar 21 11857824056625223 (3^21*v)
  rw [show iterar 45 13864559543664031=27044107852121687 by decide +kernel,
      show peso 45 13864559543664031=29 by decide +kernel] at a
  rw [show iterar 21 11857824056625223=27044107852121687 by decide +kernel,
      show peso 21 11857824056625223=14 by decide +kernel] at b
  have z : n (B v)=13864559543664031+2^45*(729*v) := by unfold n B; omega
  rw [z]
  exact ⟨_,21,by omega,by omega, b.1.trans (Eq.trans (by omega) a.1.symm),by omega⟩

theorem sin_dos :
    probar ⟨1,1,1⟩ 56 31 1076885558738335 25649407252758528
      2100565048834964 (3^35) 0 1=true := by decide +kernel

theorem nuevo (v : Nat) : ¬ Llega (n (A v)) 45 2 := by
  rintro ⟨x,j,_,mn,e,p⟩
  rw [(sitio v).1] at e
  rw [(sitio v).2] at p
  rw [show n (A v)=1076885558738335+25649407252758528*v by unfold n A; omega] at mn
  have a := (correcto _ 56 sin_dos mn p e).2
  simp [Admitido] at a
  omega

theorem inicial {t h : Nat} (c : h≤16) (b : Llega (n t) h 6) : Vieja t := by
  obtain ⟨m,j,pos,mn,e,p⟩ := b
  obtain ⟨j',e',w'⟩ := IntervaloImpar.prolongar e c
  have s : Llega (n t) 16 6 := ⟨m,j',pos,mn,e',by omega⟩
  apply Classical.byContradiction
  intro a
  by_cases l : Llega (n t) 16 2
  · obtain ⟨x,i,px,cx,ex,wx⟩ := l
    have g := DesplazaCuatro.hasta16 (by decide : 16≤16)
      (show Llega (n t) 16 4 from ⟨x,i,px,cx,ex,by omega⟩)
    exact a (.inl g)
  have r := (doble (by decide) (by decide) a l s).1
  omega

theorem cuarenta_y_cinco (t h : Nat) (fin : h≤45) :
    Llega (n t) h 6 ↔ Llega (n t) h 2 ∨ Vieja t ∨ (h=45 ∧ ∃ v, t=A v) := by
  constructor
  · intro b
    by_cases l : Llega (n t) h 2
    · exact .inl l
    right
    by_cases a : Vieja t
    · exact .inl a
    by_cases c : h≤16
    · exact .inl (inicial c b)
    obtain ⟨rfl,v,g|g⟩ := doble (by omega) fin a l b
    · exact .inr ⟨rfl,v,g⟩
    rw [g] at l
    exact False.elim (l (descuento v))
  rintro (⟨m,j,p,c,e,w⟩|r|⟨rfl,v,rfl⟩)
  · exact ⟨m,j,p,c,e,by omega⟩
  · exact desde_cero r
  obtain ⟨p,c,_,e,w⟩ := testigo v
  exact ⟨_,54,p,c,e,Nat.le_of_eq w⟩

theorem estricta (v h : Nat) (fin : h<45) :
    ¬ Llega (n (A v)) h 6 ∧ Llega (n (A v)) 45 6 ∧ ¬ Llega (n (A v)) 45 4 := by
  have f : ¬ Vieja (A v) := by unfold Vieja A; omega
  have u := nuevo v
  refine ⟨?_,(cuarenta_y_cinco _ _ (by decide)).mpr (.inr (.inr ⟨rfl,v,rfl⟩)),?_⟩
  · intro b
    rcases (cuarenta_y_cinco _ _ (by omega)).mp b with ⟨m,j,p,c,e,w⟩|g|⟨g,_⟩
    · obtain ⟨i,ei,wi⟩ := IntervaloImpar.prolongar e (by omega : h≤45)
      exact u ⟨m,i,p,c,ei,by omega⟩
    · exact f g
    omega
  intro b
  exact ((DesplazaCuatro.ciento_dieciseis _ _ (by decide)).mp b).elim u (fun g => f (.inl g))
end PrimeraSeis
#print axioms PrimeraSeis.testigo
#print axioms PrimeraSeis.descuento
#print axioms PrimeraSeis.nuevo
#print axioms PrimeraSeis.cuarenta_y_cinco
#print axioms PrimeraSeis.estricta
