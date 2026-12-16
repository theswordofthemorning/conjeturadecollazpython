/- Prueba de recorte simultáneo. Un testigo puede pasar por una izquierda
   externa. Para la necesidad sólo se pide separación en el giro afectado. -/
import BifurcacionGiroY
namespace RecorteTotalY
open Salidas VecinasPrefijo TerminalesHuella ComponenteTerminal
open GiroY SustituirY VisitaGiroY RedGiroY RedHuellas
open RecorteGiroY CorteLocalY BifurcacionGiroY SumideroTerminal

variable {L H n m x e c i : Nat} {D : Nat → Prop} {f : Nat → Nat}

theorem admitido (k : Conserva L D x) : Admite L x := by
  rcases k with ⟨l,q,h⟩|⟨l,q,_,h⟩
  · exact ⟨l,q,Or.inl h⟩
  exact ⟨l,q,Or.inr h⟩

theorem exacto (g : Giro e c n m) (q : Selector f)
    (u : ∀ n, D n → n<L → Corta L H n) (k : m<L)
    (v : ¬Hacia L H f (marca c n) (f (54*m+13))) :
    Recorte L H D (marca c n) (81*m+20) ↔
      ∃ x, Conserva L D x ∧ Toca H x (72*m+17) := by
  rw [localiza g q u k v]
  have j : ∀ y, Conserva L D y →
      ((Hojas H y (marca c n) ∧ Hojas H y (f (54*m+13))) ↔ Toca H y (72*m+17)) := by
    intro y a
    have z := BifurcacionGiroY.equivalencia (H:=H) q (admitido a) (fuente g).1
    rw [show 18*(3*m)+13=54*m+13 by omega,show 24*(3*m)+17=72*m+17 by omega] at z
    exact z v
  exact ⟨fun ⟨y,a,b⟩ => ⟨y,a,(j y a).mp b⟩,fun ⟨y,a,b⟩ => ⟨y,a,(j y a).mpr b⟩⟩

theorem suficiente (g : Giro e c n m) (k : m<L) (a : Conserva L D x)
    (u : Toca H x (72*m+17)) : Recorte L H D (marca c n) (81*m+20) := by
  rw [show 72*m+17=24*(3*m)+17 by omega] at u
  obtain ⟨j,h,r⟩ := u
  have b := (fuente g).1
  have y : Hojas H x (marca c n) :=
    ⟨j,h,unir r (unir (uno (FuenteTerminal.ramaR (3*m))) b.1),b.2⟩
  obtain ⟨s,t⟩ := hay (show 0<18*(3*m)+13 by omega)
  have z : Hojas H x s :=
    ⟨j,h,unir r (unir (uno (FuenteTerminal.ramaD (3*m))) t.1),t.2⟩
  have p := FechasTerminales.paso (FechasTerminales.impar (by omega : (18*(3*m)+13)%2=1)) t
  rw [show T (18*(3*m)+13)=81*m+20 by unfold T;split <;> omega] at p
  exact .unir (.vuelta (camino a y)) (.unir (camino a z) (.vuelta (.inicial k p)))

def Visita (H x e c n : Nat) :=
  ∃ i, (iterar i x=81*n+20 ∧ i+(e+3)≤H) ∨
    (iterar i x=9*izquierda c n+2 ∧ i+(e+1)≤H)

theorem visita (g : Giro e c n m) (y : Visita H x e c n) : Toca H x (72*m+17) := by
  rw [show 72*m+17=24*(3*m)+17 by omega]
  obtain ⟨j,⟨v,h⟩|⟨v,h⟩⟩ := y
  · obtain ⟨a,_,_,r⟩ := InicioArcoY.preparar g
    have k : iterar 2 (81*n+20)=a := by
      change T (T _)=_
      unfold T;split <;> split <;> omega
    have z := RelojFuente.fecha r (Nat.le_refl _)
    rw [Nat.sub_self] at z
    refine ⟨_,h,?_⟩
    rw [sumar,v,show e+3=2+(e+1) by omega,sumar,k]
    exact RelojFuente.alcanza z
  have z := RelojFuente.fecha (RelojFuente.inicial (fuente g).2 (reloj g)) (Nat.le_refl _)
  rw [Nat.sub_self] at z
  exact ⟨_,h,by rw [sumar,v];exact RelojFuente.alcanza z⟩

theorem simultaneo (u : ∀ n, D n → n<L → Corta L H n)
    (p : ∀ n e c m, D n → n<L → Giro e c n m → L≤izquierda c n → e+3≤H → m<L →
      ∃ x, Conserva L D x ∧ Visita H x e c n) :
    ∀ x y, Red L H x y ↔ Recorte L H D x y := by
  apply (criterio u).mpr
  intro n e c m d k g a b t
  obtain ⟨x,r,w⟩ := p n e c m d k g a b t
  exact suficiente g t r (RecorteTotalY.visita g w)

end RecorteTotalY
#print axioms RecorteTotalY.exacto
#print axioms RecorteTotalY.suficiente
#print axioms RecorteTotalY.visita
#print axioms RecorteTotalY.simultaneo
