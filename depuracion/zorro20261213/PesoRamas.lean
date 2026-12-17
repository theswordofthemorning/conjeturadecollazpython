/- Cada bajada deja su intervalo horario dentro del del padre. -/
import PesoCruces
namespace PesoRamas
open VecinasPrefijo TerminalesHuella FuenteTerminal PesoFlechas PesoCruces
variable {U : Nat → Prop} {a b : Nat}

theorem erre (u : Cubre U a) (ih : Anteriores U a)
    (r : a%3=2) (f : 3*b+1=2*a) : Encierra U a b 0 := by
  constructor
  · intro i
    rw [ir r f]
    exact .cero
  intro i
  by_cases p : a%2=0
  · exact (rp ih r f p i).1
  by_cases d : a%4=1
  · exact (rd u ih r f d (b:=b) (c:=(3*a+1)/4) (by omega) i).1
  by_cases v : Baja a (a/2)
  · exact (rv ih r f d (by omega) v i).1
  suffices Z a i=Z b i by rw [this]; exact .cero
  unfold Z
  rw [UltimaHoja.ultima,if_neg (by omega : ¬a≤1),if_neg d,if_neg v,if_pos r,
      B,if_neg (by omega : ¬a≤1),if_neg d,if_neg v,if_pos r,
      show (2*a-1)/3=b by omega]

theorem de (u : Cubre U a) (ih : Anteriores U a)
    (k : a>1) (d : a%4=1) (f : 4*b=3*a+1) : Encierra U a b 1 := by
  constructor
  · intro i
    by_cases r : a%3=2
    · exact (rd u ih r (b:=(2*a-1)/3) (by omega) d f i).2
    rw [idoble k r d f]
    exact .cero
  intro i
  rw [zd k d f]
  exact .cero

theorem media (ih : Anteriores U a) (k : a>1) (v : Baja a (a/2)) :
    Encierra U a (a/2) 1 := by
  by_cases d : a%4=1
  · exact dv ih d k v
  constructor
  · intro i
    by_cases r : a%3=2
    · have h : 3*((2*a-1)/3)+1=2*a := by omega
      by_cases p : a%2=0
      · exact (rp ih r h p i).2
      exact (rv ih r h d (by omega) v i).2
    rw [im k r d v]
    exact .cero
  intro i
  rw [zm k d v]
  exact .cero

theorem elegir {F : Nat → Nat → Prop} (g : 0<a) (v : Baja a b)
    (r : a%3=2 → 3*b+1=2*a → F b 0)
    (d : a>1 → a%4=1 → 4*b=3*a+1 → F b 1)
    (m : a>1 → Baja a (a/2) → F (a/2) 1) : ∃ j, F b j := by
  have k : 1<a := by have := menor g v; omega
  rcases v with p|p|p|p
  · rw [p.2]
    exact ⟨1,m k (Or.inl ⟨p.1,rfl⟩)⟩
  · exact ⟨1,d k p.2.1 p.2.2⟩
  · exact ⟨0,r p.1 p.2⟩
  rw [p.2.2.1] at ⊢
  rw [p.2.2.1] at p
  exact ⟨1,m k (Or.inr (Or.inr (Or.inr p)))⟩

theorem reloj (g : 0<a) (u : Cubre U a) : Reloj U a := by
  induction a using Nat.strongRecOn with
  | ind a paso =>
    have ih : Anteriores U a := fun _ t y w =>
      paso _ y t (fun _ z => u _ (unir w z))
    refine ⟨?_,fun _ => erre u ih,fun _ => de u ih,media ih⟩
    intro i
    by_cases t : Terminal a
    · rw [(fin g t i).1,(fin g t i).2]
      exact .cero
    obtain ⟨b,h⟩ := Classical.byContradiction (fun q : ¬∃ b, Baja a b =>
      t fun b z => q ⟨b,z⟩)
    obtain ⟨j,k⟩ := elegir (F:=Encierra U a) g h (erre u ih) (de u ih) (media ih)
    have v := menor g h
    exact .suma (k.1 i) (.suma ((ih _ v.1 v.2.1 (uno h)).1 _) (k.2 i))

theorem ruta (g : 0<a) (u : Cubre U a) (h : Ruta a b) :
    ∃ j, Encierra U a b j := by
  obtain ⟨_,p⟩ := h
  induction p with
  | fin => exact ⟨0,fun _ => .cero,fun _ => .cero⟩
  | @paso a b n c l _ ih =>
    have r := reloj g u
    obtain ⟨j,k⟩ := elegir (F:=Encierra U a) g l (r.2.1 b) (r.2.2.1 b) r.2.2.2
    obtain ⟨m,t⟩ := ih (menor g l).1 (bajar u l)
    refine ⟨j+m,?_,?_⟩
    · intro i
      rw [← Nat.add_assoc]
      exact .suma (k.1 i) (t.1 _)
    intro i
    rw [← Nat.add_assoc]
    exact .suma (t.2 _) (k.2 i)
end PesoRamas
#print axioms PesoRamas.erre
#print axioms PesoRamas.media
#print axioms PesoRamas.reloj
#print axioms PesoRamas.ruta
