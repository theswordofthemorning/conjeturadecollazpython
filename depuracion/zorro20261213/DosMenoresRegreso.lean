/- Las dos secciones de la aplicación de primer regreso
   que eligen sus dos menores antecedentes. -/
import OrdenRegreso
namespace DosMenoresRegreso
open RegresoTotal RetornoElegido TramoGeneral FibraRegreso ComunRegreso OrdenRegreso

def Par (j m n : Nat) :=
  (∃ t, Primero m j t) ∧ (∃ t, Primero n j t) ∧ m<n ∧
  m%4≠2 ∧ Segundo n ∧ (n=2*m ∨ n=8*m+2) ∧
  ∀ l t, Primero l j t → (l=m ∨ l=n ∨ (n<l ∧ l%16=14))

variable {j e v x y r b t f : Nat}

theorem pareja (w : Valor j e v) (a : Bloque x j r b) (u : x%9=2)
    (g : Bloque y j t f) (h : y%9=5)
    (q : (x=centro e v ∧ y=2*centro e v+1) ∨
         (x=2*centro e v+1 ∧ y=centro e v)) :
    Par j (x/9) (4*y/9) := by
  have i : Inicio (x/9) x 0 := ⟨by omega,by omega,by omega⟩
  have k : Inicio (4*y/9) y 1 := ⟨by omega,by omega,by omega⟩
  have z := ajuste a (by omega)
  have p := ajuste g (by omega)
  refine ⟨⟨_,fecha i a⟩,⟨_,fecha k g⟩,by omega,by omega,by unfold Segundo;omega,by omega,?_⟩
  intro l d c
  obtain ⟨r,b,jj⟩ := caracterizacion.mp ⟨d,c⟩
  have m := forma w jj
  unfold Perfil at m
  rcases m with ⟨_,m⟩|⟨_,m⟩|m <;> omega

theorem dos (j : Nat) : ∃ m n, Par j m n := by
  obtain ⟨e,v,w,_⟩ := CuentaRegreso.todos j
  obtain ⟨a,g⟩ := extremos w
  rcases residuos w with u|u
  · exact ⟨_,_,pareja w a u g (by omega) (Or.inl ⟨rfl,rfl⟩)⟩
  exact ⟨_,_,pareja w g (by omega) a u (Or.inr ⟨rfl,rfl⟩)⟩

theorem segundo (j : Nat) :
    ∃ n, Segundo n ∧ (∃ t, Primero n j t) ∧
      ∀ l t, Segundo l → Primero l j t → l=n := by
  obtain ⟨m,n,_,h,_,u,s,_,q⟩ := dos j
  refine ⟨n,s,h,?_⟩
  intro l t a b
  have := q l t b
  unfold Segundo at a
  omega

#print axioms pareja
#print axioms dos
#print axioms segundo
end DosMenoresRegreso
