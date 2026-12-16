/- Compresión simultánea de las incidencias derechas. No se ordenan los
   índices de los destinos. La inducción se hace sobre la fecha testigo. -/
import FechaGiroY
namespace RedGiroY
open GiroY TerminalesHuella RedHuellas ComponenteTerminal Salidas
open FechaGiroY SustituirY

def Corta (L H n : Nat) := ∃ e c m, Giro e c n m ∧
  (izquierda c n<L ∨ H<e+3 ∨ m<L)

inductive Compacta (L H : Nat) (f : Nat → Nat) : Nat → Nat → Prop where
  | izquierda {l s : Nat} : l<L → Hojas H (9*l+2) s → Compacta L H f (9*l+2) s
  | inicial {n s : Nat} : n<L → Hoja (81*n+20) s → Compacta L H f (81*n+20) s
  | completa {n s : Nat} : n<L → ¬Corta L H n → Hojas H (81*n+20) s →
      Compacta L H f (81*n+20) s
  | puente {e c n m : Nat} : n<L → Giro e c n m → L≤izquierda c n → e+3≤H → m<L →
      Compacta L H f (marca c n) (f (81*m+20))
  | vuelta {x y : Nat} : Compacta L H f x y → Compacta L H f y x
  | unir {x y z : Nat} : Compacta L H f x y → Compacta L H f y z → Compacta L H f x z

variable {L H n m s t e c x y i : Nat} {f : Nat → Nat}

theorem origen (g : Giro e c n m) : Hoja (81*n+20) (marca c n) :=
  (InicioArcoY.inicial g (fuente g).1).mpr rfl

theorem expandir (q : Selector f) (u : Compacta L H f x y) : Red L H x y := by
  induction u with
  | izquierda h p => exact .hoja h (Or.inl rfl) p
  | inicial h p => exact .hoja h (Or.inr rfl) ⟨0,Nat.zero_le _,p⟩
  | completa h _ p => exact .hoja h (Or.inr rfl) p
  | @puente e c n m h g _ r k =>
    obtain ⟨a,b,z⟩ := FechaGiroY.puente g r
    have v := q _ (by omega : 0<81*m+20)
    exact .unir (.vuelta (.hoja h (Or.inr rfl) ⟨0,Nat.zero_le _,origen g⟩))
      (.unir (.hoja h (Or.inr rfl) b)
      (.unir (.vuelta (.hoja k (Or.inr rfl) ⟨0,Nat.zero_le _,z⟩))
        (.hoja k (Or.inr rfl) ⟨0,Nat.zero_le _,v⟩)))
  | vuelta _ ih => exact .vuelta ih
  | unir _ _ ih ij => exact .unir ih ij

theorem derecha (q : Selector f) (k : n<L) (r : i≤H) (a : Hoja (iterar i (81*n+20)) s) :
    Compacta L H f (81*n+20) s := by
  induction i using Nat.strongRecOn generalizing n with
  | ind i ih =>
    have p : Hojas H (81*n+20) s := ⟨i,r,a⟩
    by_cases z : Corta L H n
    case neg => exact .completa k z p
    obtain ⟨e,c,m,g,d⟩ := z
    have b : Compacta L H f (81*n+20) (marca c n) := .inicial k (origen g)
    by_cases j : izquierda c n<L
    · have u := IndiceTerminal.contiene (fuente g).2
      exact .unir b (.unir (.vuelta (.izquierda j ⟨0,Nat.zero_le _,u⟩))
        (.izquierda j (caben g p)))
    by_cases w : i<e+3
    · rwa [previa g w a]
    have t : m<L := by omega
    have l : Compacta L H f (81*n+20) (81*m+20) :=
      .unir b (.unir (.puente k g (by omega) (by omega) t)
        (.vuelta (.inicial t (q _ (by omega)))))
    by_cases v : i≤e+6+c
    · have u := (EtiquetasArcoY.regreso (t:=s) g (fuente g).1).mp ⟨i,v,a⟩
      rcases u with o|o
      · rwa [o]
      exact .unir l (.inicial t o)
    have u := (EtiquetasArcoY.despues (H:=i) (t:=s) g (fuente g).1 (by omega)).mp
      ⟨i,Nat.le_refl _,a⟩
    rcases u with o|⟨j,y,z⟩
    · rwa [o]
    exact .unir l (ih j (by omega) t (by omega) z)

theorem equivalencia (q : Selector f) : Red L H x y ↔ Compacta L H f x y := by
  refine ⟨fun r => ?_,expandir q⟩
  induction r with
  | hoja h l a =>
    rcases l with rfl|rfl
    · exact .izquierda h a
    obtain ⟨i,w,p⟩ := a
    exact derecha q h w p
  | vuelta _ ih => exact .vuelta ih
  | unir _ _ ih ij => exact .unir ih ij

end RedGiroY
#print axioms RedGiroY.origen
#print axioms RedGiroY.expandir
#print axioms RedGiroY.derecha
#print axioms RedGiroY.equivalencia
