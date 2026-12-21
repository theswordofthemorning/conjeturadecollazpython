import RelojLocal

/- Intercambiar dos imágenes. La segunda flecha volvía al prefijo del
   origen. La espera en el último sitio hace que ningún menor pueda
   aprovechar el cambio. -/
namespace CerrarVisita
open RelojLocal Salidas

def cambio (f : Mapa) (v w y : Nat) :=
  if y=v then f w else if y=w then f v else f y

variable {f : Mapa} {v w x y i j d : Nat}

theorem ajena (f : Mapa) {v w y : Nat} (a : y≠v) (b : y≠w) : cambio f v w y=f y := by
  simp [cambio,a,b]

theorem pos (p : positivo f) (a : 0<v) (b : 0<w) : positivo (cambio f v w) := by
  intro y h
  unfold cambio
  split
  · exact p _ b
  split
  · exact p _ a
  exact p _ h

theorem interior (p : positivo f) (a : 0<v) (b : 0<w) (s : 0<x)
    (l : f v<x) (r : f w<x) (j d : Nat) :
    llega (cambio f v w) x j d ↔ llega f x j d := by
  apply plazos (pos p a b) p _ s
  intro y _
  unfold cambio
  split
  · subst y; right; omega
  split
  · subst y; right; omega
  exact Or.inl rfl

theorem camino (i : Nat) (a : ∀ t<i,ruta f t y≠v) (b : ∀ t<i,ruta f t y≠w) :
    ruta (cambio f v w) i y=ruta f i y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ruta,ih (fun t r=>a t (by omega)) (fun t r=>b t (by omega)),ruta]
    exact ajena _ (a i (by omega)) (b i (by omega))

theorem menor (a : espera f x j) (b : ruta f j x=v) (c : ruta f d w=v)
    (h : 0<y) (g : y<x) (n : Nat) :
    ruta (cambio f v w) n y = ruta f n y ∧ ruta f n y ≠ v := by
  have t : ∀ l,ruta f l y≠v := by
    intro l e
    exact a ⟨l,y,l,h,g,Nat.le_refl _,e.trans b.symm⟩
  have u : ∀ l,ruta f l y≠w := by
    intro l e
    exact t (l+d) (by rw [suma,e,c])
  exact ⟨camino n (fun l _=>t l) (fun l _=>u l),t n⟩

theorem infinito (a : espera f x j) (b : ruta f j x=v) (c : ruta f d w=v)
    (l : ruta (cambio f v w) j x=v)
    (m : ∃ n,0<n ∧ ruta (cambio f v w) n v=v) :
    minimo (cambio f v w) x := by
  obtain ⟨q,p,e⟩:=m
  let g:=cambio f v w
  have rep : ∀ k, ruta g (j+q*k) x=v := by
    intro k
    induction k with
    | zero => simpa [g] using l
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,suma,ih,e]
  intro k
  rintro ⟨n,y,t,r,s,_,eq⟩
  have h : k≤j+q*k:=by have := Nat.le_mul_of_pos_left k p; omega
  obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le h
  obtain ⟨z,falla⟩:=menor a b c r s (t+u)
  apply falla
  rw [←z,suma,eq,←suma,←hu]
  exact rep k

theorem vuelta (a : ruta f j x=v) (b : i≤j) (c : ruta f d (f w)=ruta f i x)
    (evita : ∀ t<j,ruta f t x≠v ∧ ruta f t x≠w)
    (extra : ∀ t<d,ruta f t (f w)≠v ∧ ruta f t (f w)≠w) :
    ruta f (d+1+(j-i)) w=v ∧ ruta (cambio f v w) j x=v ∧
    ruta (cambio f v w) (d+1+(j-i)) v=v := by
  have h := camino j (fun t h => (evita t h).1) (fun t h => (evita t h).2)
  have k := camino i (fun t h => (evita t (by omega)).1) (fun t h => (evita t (by omega)).2)
  have z := camino d (fun t h => (extra t h).1) (fun t h => (extra t h).2)
  have r : cambio f v w v=f w := by simp [cambio]
  rw [show d+1=1+d by omega]
  refine ⟨?_,h.trans a,?_⟩
  · rw [suma,suma,show ruta f 1 w=f w from rfl,c,←suma,Nat.add_sub_of_le b,a]
  rw [suma,suma,show ruta (cambio f v w) 1 v=f w from r,z,c,←k,←suma,Nat.add_sub_of_le b,h,a]

theorem cerrar (libre : espera f x j) (a : ruta f j x=v) (b : i≤j)
    (c : ruta f d (f w)=ruta f i x)
    (evita : ∀ t<j,ruta f t x≠v ∧ ruta f t x≠w)
    (extra : ∀ t<d,ruta f t (f w)≠v ∧ ruta f t (f w)≠w) :
    minimo (cambio f v w) x ∧ ruta (cambio f v w) (d+1+(j-i)) v=v ∧
    ∀ y,0<y → y<x → ∀ n,ruta (cambio f v w) n y=ruta f n y := by
  obtain ⟨u,h,k⟩:=vuelta a b c evita extra
  exact ⟨infinito libre a u h ⟨_,by omega,k⟩,k,fun _ p q n => (menor libre a u p q n).1⟩

#print axioms pos
#print axioms interior
#print axioms menor
#print axioms infinito
#print axioms vuelta
#print axioms cerrar
end CerrarVisita
